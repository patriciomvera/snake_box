import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359083) (lf 738672806958759958) (lf 57349)) (node (lf 12013887651) (lf 954873077803057176) (lf 12013887651) (lf 12013887651)) (node (lf 4899512329) (lf 900814490588217388) (lf 4899512329) (lf 4899512329)) (node (lf 1908841) (lf 1117019159479009382) (lf 1908841) (lf 1908841))) (node (node (lf 900799099506311300) (lf 85771235967004) (lf 1044939579503476798) (lf 900799099506311300)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 663631) (lf 954863182601158710) (lf 663631) (lf 663631)) (node (lf 974931) (lf 1130494776270176282) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 7114014727) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 8265105201110486532124) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060220809366) (lf 7517061178) (lf 122060220809366) (lf 122060220809366)) (node (lf 17248821441) (lf 5460866824533992112136) (lf 17248821441) (lf 17248821441))) (node (node (lf 85772310036618) (lf 918820090991050776) (lf 85772310036618) (lf 85772310036618)) (node (lf 4765294659) (lf 13422641224) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 954875278705459276) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391789) (lf 666609715362562060) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335429) (lf 3375481) (lf 7453250302382673575962) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1117004865827602456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1130494775062216712) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000833945388945089052676) (lf 737291) (lf 1044942872669372484) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 7822239228152575868956) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 8486511180285328752694) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 137999715713060) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 1008916276754251848) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 11543199788) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967253) (lf 8486457142587358347328) (lf 8120967253) (lf 8120967253)) (node (lf 3211529) (lf 7674521149379438624776) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 15435874328) (lf 14832345229) (lf 14832345229)) (node (lf 55531042054213) (lf 136353669906516) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821471) (lf 1035940071998275660) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 7010456379322219577356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 936838887815823396) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 123151745499160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 864791188308705334) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 1130494775330652172) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 94561892663303) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 85769020981276) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 105560230330426) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130743) (lf 1130507971483648042) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 117657073041494) (lf 14295408773) (lf 14295408773)) (node (lf 4362592315) (lf 116560447045686) (lf 4362592315) (lf 4362592315)) (node (lf 12765570287955625001034) (lf 918844281186779208) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 792708305905909768) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 94565516541976) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 136354475212896) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 1117009263874408532) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342663) (lf 7453277316283856453644) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 123154631229464) (lf 8560081977201117233194) (lf 1105927)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 9150449851752004452406) (lf 130306155323589) (lf 130306155323589)) (node (lf 925799) (lf 1130514567077117972) (lf 925799) (lf 925799))) (node (node (lf 1433735) (lf 94565516541963) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 900805694897848348) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 116554273030202) (lf 121510330785941) (lf 121510330785941)) (node (lf 892989) (lf 114361558278224) (lf 892989) (lf 892989))) (node (node (lf 13745439023113) (lf 123152416636939) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356260913) (lf 917562) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 1035937872303833160) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8560172030501967134728) (lf 3375389) (lf 3375389))) (node (node (lf 123158188490896) (lf 116553870163992) (lf 123158188490896) (lf 123158188490896)) (node (lf 98531217821735768159698950) (lf 954857684640153644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1117010363386036310) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 6272631656766815633428) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3506539) (lf 101165136658454) (lf 548869)) (node (lf 1315075282931302404) (lf 1026930672914726936) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874249) (lf 8265060173910305767468) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 137998776573974) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 11543863340) (lf 1044942878038360132) (lf 1138699)) (node (lf 401455) (lf 7895981168451274506268) (lf 401455) (lf 401455)) (node (lf 6375989319) (lf 9150539923744552026166) (lf 6375989319) (lf 6375989319)) (node (lf 13651122103079349665842) (lf 138001058578458) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1450129) (lf 7516667915) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925142) (lf 85769021243420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 900825484630753344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 6493884492663606050824) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069845) (lf 1008892084880637976) (lf 51129237069845) (lf 51129237069845)) (node (lf 5570650179) (lf 123158993305676) (lf 5570650179) (lf 5570650179)) (node (lf 123160269340830) (lf 963882477557563468) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244337) (lf 8559955859918876213260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3473785) (lf 909828290133966874) (lf 1597575)) (node (lf 100617059360931) (lf 1026937269984591896) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979607107) (lf 9150548925446248644652) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108541542600) (lf 1130507969201946632) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 15436144742) (lf 1044949469739221062) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 8412535038512355262492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858317001) (lf 1026920777712959542) (lf 114912858317001) (lf 114912858317001)) (node (lf 991351) (lf 1130496976098770982) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 112157300195339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455803985946) (lf 116559775957036) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120868889) (lf 8265105220901695832128) (lf 8120868889) (lf 8120868889)) (node (lf 3326217) (lf 693629114103578632) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 819749693805658136) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 14362214486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 8412679184486756958292) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 8191048000041778364428) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 196619) (lf 882806693175001126) (lf 2483200005)) (node (lf 783720904639398026) (lf 1026943867054456856) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 100061598400566) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 1130507969470382092) (lf 7584194637) (lf 7584194637))) (node (node (lf 385055) (lf 918828891312324652) (lf 385055) (lf 385055)) (node (lf 1466515) (lf 7527136358968959959068) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 954873077803057210) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 1130517867088445482) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47832447000599) (lf 117654858416139) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 12214681654) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287405265141786) (lf 954873078205808712) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 882806691161735176) (lf 3277077) (lf 3277077))) (node (node (lf 12953313437) (lf 900819985864507416) (lf 12953313437) (lf 12953313437)) (node (lf 125908377182341) (lf 136354743648356) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 117655261102166) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375437) (lf 909828289194442764) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 10470121500) (lf 7453340383171314171946) (lf 581639)) (node (lf 97318390292621) (lf 109961632350236) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 900819987072614454) (lf 121509793800333) (lf 121509793800333)) (node (lf 876623) (lf 1130493676490096662) (lf 876623) (lf 876623))) (node (node (lf 1695919) (lf 864791188308672523) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 918820091930968092) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960574963860) (lf 117653784674362) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056429) (lf 138001460543550) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 125351439925259) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 116561118134336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832803997) (lf 8486529204579442917448) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 1044909887320539144) (lf 3178789) (lf 3178789))) (node (node (lf 2886000675) (lf 7114014744) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 94565516656684) (lf 57729259987013) (lf 57729259987013)) (node (lf 6913024039) (lf 126450951569498) (lf 6913024039) (lf 6913024039)) (node (lf 3539291) (lf 828755799856988180) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 936831191234428950) (lf 548875)) (node (lf 125905692565667) (lf 954875276826345496) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 9150503889449974857772) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454227529) (lf 138001460928574) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 614411) (lf 475147) (lf 936859785516154954) (lf 614411)) (node (lf 4228243495) (lf 8486276978811053899804) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 8486466144289054965814) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1130514567479771162) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 105559156588555) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 8486511165991677591580) (lf 12953526455) (lf 12953526455)) (node (lf 5839167513) (lf 900825486107148352) (lf 5839167513) (lf 5839167513)) (node (lf 3260675) (lf 7010429355525432049672) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020038557708) (lf 11543085080) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15235326147) (lf 136353133035596) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 8412724216084984234060) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 6493929530858903093260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3375485) (lf 7453367395972985421850) (lf 1335443)) (node (lf 819750800901554310) (lf 1117009263874179096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 9150593961442522431532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 1130517864806744072) (lf 7315742795) (lf 7315742795))) (node (node (lf 6346382602072256233604) (lf 1138794) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 900805692213379100) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 9150620988537844842550) (lf 114912724066449) (lf 114912724066449)) (node (lf 974951) (lf 1130507971215212582) (lf 974951) (lf 974951))) (node (node (lf 83418980732527781374738436) (lf 1008922874092453972) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124077) (lf 125355869110316) (lf 4094124077) (lf 4094124077)) (node (lf 8120770585) (lf 9150548936441364922432) (lf 8120770585) (lf 8120770585)) (node (lf 3260685) (lf 738665110377365512) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 918828887084204056) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 15435874394) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 116555346821204) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7453232280287582666764) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 109960223064088) (lf 999900283486847014) (lf 11074084997)) (node (lf 1417261) (lf 1117015860944044056) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1116992771199549494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 1130517865075179532) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 963864887586111532) (lf 1187975) (lf 1187975)) (node (lf 12416606357) (lf 8412580074508629049372) (lf 12416606357) (lf 12416606357)) (node (lf 14430134467) (lf 1035937872303685690) (lf 14430134467) (lf 14430134467)) (node (lf 136905775456441) (lf 1130511270421233712) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517546408279781031942) (lf 1117010364392734806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372703) (lf 13422362682) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869901) (lf 9150539933640156676168) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 1044936277747367944) (lf 3227927) (lf 3227927))) (node (node (lf 15100780689) (lf 100061598367768) (lf 15100780689) (lf 15100780689)) (node (lf 8412670170696942895236) (lf 917610) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132901) (lf 9150593984532266614870) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244369) (lf 909804095509413900) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 864776894657298443) (lf 7674701315354766327856) (lf 1122313)) (node (lf 97318390243469) (lf 123155772080156) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 900819988549009462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194609) (lf 138001058545686) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288473613) (lf 1008906378532012043) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 918820093407363100) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 7114276922) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 138001863196740) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 9329049706) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575609) (lf 12885819456) (lf 12953575609) (lf 12953575609)) (node (lf 6510338139) (lf 1035937872975020104) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 6644129827) (lf 954868679756480536) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453641) (lf 7896071249239915102252) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643239) (lf 1035951067114553440) (lf 128108608643239) (lf 128108608643239)) (node (lf 3514795) (lf 882786895523250196) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1026932871938015256) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249731208) (lf 954857686116761644) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282196222757368004680) (lf 1130484879457419272) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1663115) (lf 13422878792) (lf 999903577189695550) (lf 1663115)) (node (lf 11879702695) (lf 819740897981153308) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1035927976699183158) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 1130496975964553252) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 105560632983563) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1026906484061798428) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120885321) (lf 918839884214009920) (lf 8120885321) (lf 8120885321)) (node (lf 3482023) (lf 8191020976244990836744) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 14227767320) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 125358553464916) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 8486529206778466173004) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473723) (lf 8559964867118130970636) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3473789) (lf 8560054952304818077732) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1035945568885194776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263389532298) (lf 9150611975841031946284) (lf 113263389532298) (lf 113263389532298)) (node (lf 7181262891) (lf 1130484879725854732) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046286980775231620) (lf 16643981323) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 85767947239452) (lf 97318457409680) (lf 97318457409680)) (node (lf 8265082710607389065360) (lf 105559156588602) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798647) (lf 1130517866820010022) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 116555749425163) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 136350985551916) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189211) (lf 1035933474525855808) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 6494019600652427411464) (lf 3211535) (lf 3211535))) (node (node (lf 1564831) (lf 1008900880973791256) (lf 1564831) (lf 1564831)) (node (lf 117111747322053) (lf 125359358771296) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 9150593983432754987092) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7453250294686092181516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 117656804573208) (lf 999890383050162214) (lf 13221601413)) (node (lf 59926672416811) (lf 126450951569432) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713566560397) (lf 864791190053584950) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307430383788) (lf 1130496974890811412) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1302667) (lf 1008900883859898412) (lf 1302667) (lf 1302667)) (node (lf 12349489300) (lf 7822320292945868685340) (lf 12349489300) (lf 12349489300)) (node (lf 5704933445) (lf 112156226453562) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477880) (lf 1130525564072607792) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 963857191810515078) (lf 7114276875) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565935485086) (lf 15033172026) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321693) (lf 963880278534307912) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 8560145008904202862600) (lf 3162395) (lf 3162395))) (node (node (lf 123155906789520) (lf 100063074762776) (lf 123155906789520) (lf 123155906789520)) (node (lf 98530627489893313900199942) (lf 7084369473998944649260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070778040484) (lf 1035945569153761366) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178841) (lf 8191264172823892541452) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205138888510980100) (lf 963856091493089308) (lf 999895880608301104) (lf 9740205138888510980100)) (node (lf 1062946280693907620) (lf 10469900316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 8412634131997808754742) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 1130517865746268182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 112159514787898) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 954848890023739420) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 1117015860944044090) (lf 52232641372183) (lf 52232641372183)) (node (lf 778303) (lf 138003608223814) (lf 778303) (lf 778303))) (node (node (lf 85232590957989897410068490) (lf 819740897712504856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248559289) (lf 117661166649416) (lf 17248559289) (lf 17248559289)) (node (lf 6376087639) (lf 7896161338824648720460) (lf 6376087639) (lf 6376087639)) (node (lf 3162411) (lf 6493920523659648335884) (lf 3162411) (lf 3162411))) (node (node (lf 15235063971) (lf 105560230330392) (lf 15235063971) (lf 15235063971)) (node (lf 5436416069) (lf 7527172396562072010796) (lf 5436416069) (lf 5436416069)) (node (lf 127558852821158) (lf 9150621013826612281444) (lf 127558852821158) (lf 127558852821158)) (node (lf 3506533) (lf 6272586621870053474326) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 90117) (lf 3391851) (lf 828753600967917590) (lf 90117)) (node (lf 15235113123) (lf 963880277192015896) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 900814490990870572) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243941) (lf 1117019159479058534) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 900799099506311300) (lf 85769423388683) (lf 107764488126532) (lf 900799099506311300)) (node (lf 3288719403) (lf 7379472334386467536924) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 765696606900404250) (lf 974899) (lf 974899))) (node (node (lf 1187977) (lf 7114014731) (lf 1187977) (lf 1187977)) (node (lf 105015642742935) (lf 963856089278496796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 7527172407557188288576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303889002688) (lf 5682227753418909384712) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 86871821664394) (lf 954848888546885656) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033730115) (lf 13422690376) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 9150539935839179931724) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457325) (lf 7453151215494289850380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3408249) (lf 7674611231267590848538) (lf 1597573)) (node (lf 10847144907794593103878) (lf 963886874261880856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50032947060803) (lf 8412679162496524402732) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835899593) (lf 1130496974085505032) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017446539126980612) (lf 1138778) (lf 8560226106682844512324) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 7896026204447548293148) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1008906379203444790) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958565) (lf 1130514568150859812) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 109960491778120) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 105564659515436) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510256153) (lf 954868681233039424) (lf 6510256153) (lf 6510256153)) (node (lf 3227913) (lf 8191029983444245594120) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 868376) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 123159664394326) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 112157703094348) (lf 15101305041) (lf 15101305041)) (node (lf 3375425) (lf 7231817308207136849932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 828755801064947750) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 125351037190168) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162635) (lf 900819985864540214) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742797) (lf 1130496974353940492) (lf 7315742797) (lf 7315742797))) (node (node (lf 253963) (lf 94561892663307) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 85769423634460) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 105560632983610) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1130511270018580522) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 1008923973335646294) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592311) (lf 12214550582) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287955625000986) (lf 8265060189303468556360) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178773) (lf 7674638242969750470664) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 1116987273641295896) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 126459138850916) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 1008923970718351446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162443) (lf 8560081960708442816524) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 9329000472) (lf 855785095679164458) (lf 73735)) (node (lf 90673421238059478307651596) (lf 100066027552796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 7527172402059630149686) (lf 114912724033677) (lf 114912724033677)) (node (lf 925775) (lf 1130517865612050452) (lf 925775) (lf 925775))) (node (node (lf 1695879) (lf 94567329038380) (lf 1695879) (lf 1695879)) (node (lf 34638307680295) (lf 9150485866255372320796) (lf 34638307680295) (lf 34638307680295)) (node (lf 117112149942421) (lf 116555346772026) (lf 117112149942421) (lf 117112149942421)) (node (lf 761917) (lf 138002669437008) (lf 761917) (lf 761917))) (node (node (lf 1677910037) (lf 123154631311456) (lf 1677910037) (lf 1677910037)) (node (lf 1441187619047702576) (lf 16643981370) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 109958679707720) (lf 15101305037) (lf 15101305037)) (node (lf 3391773) (lf 909801896486158344) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 117653516009496) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 94564040261676) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 123152416637018) (lf 7047274567) (lf 7047274567)) (node (lf 3391835) (lf 6493992585651732906004) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3539307) (lf 936849887629803542) (lf 155655)) (node (lf 10773348923200854310916) (lf 109958276907032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028745) (lf 8412634126500250615852) (lf 7047028745) (lf 7047028745)) (node (lf 62129454243913) (lf 137999716098084) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 106507) (lf 12214255627) (lf 114361557975110) (lf 106507)) (node (lf 3154468903) (lf 774704903854850076) (lf 3154468903) (lf 3154468903)) (node (lf 647239) (lf 963870381855916086) (lf 647239) (lf 647239)) (node (lf 2056439) (lf 1130507970409906202) (lf 2056439) (lf 2056439))) (node (node (lf 1712273) (lf 136348770959418) (lf 1712273) (lf 1712273)) (node (lf 9076626847213796245654) (lf 85769423896604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272597) (lf 8265042170506912530496) (lf 6510272597) (lf 6510272597)) (node (lf 3219847) (lf 630578719320277000) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 1026906483658555416) (lf 33537050976269) (lf 33537050976269)) (node (lf 6644392003) (lf 125358016593996) (lf 6644392003) (lf 6644392003)) (node (lf 123160269275294) (lf 1035940071327088716) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309873) (lf 5682272791614206427148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3539321) (lf 936849887898239002) (lf 1204363)) (node (lf 127005338427555) (lf 1035944469373550616) (lf 127005338427555) (lf 127005338427555)) (node (lf 99739700883462732043010058) (lf 94565516918828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 1130511267736879112) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 15435874315) (lf 1044957166320730182) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 8486322014807327686684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573325) (lf 9150611981338590085174) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 1130500274633703462) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 112157702848523) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 117659287601196) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120967241) (lf 8412679173491640680512) (lf 8120967241) (lf 8120967241)) (node (lf 3178765) (lf 7453178234893030866952) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 94561892663320) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115943860034904068) (lf 136353804124246) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 8486466160781729382484) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 7010501415318493364236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 1138712) (lf 101166210400294) (lf 4630683653)) (node (lf 95669055742090) (lf 1035951066443415576) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132727140365) (lf 1008906378532044854) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194605) (lf 1130511268005314572) (lf 7584194605) (lf 7584194605))) (node (node (lf 647199) (lf 954857688062918700) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 7822284264148849655836) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 963880277192015930) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 1130525563669954602) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 117657073172566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341791) (lf 12214730806) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 8412670170690432434248) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 101164197134344) (lf 3326229) (lf 3326229))) (node (node (lf 15100797085) (lf 918834384642424856) (lf 15100797085) (lf 15100797085)) (node (lf 8412670172896167502018) (lf 15435907174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425509) (lf 1117010363385856086) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457357) (lf 936849886958714892) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 774704907143184412) (lf 855785096081817648) (lf 1122439)) (node (lf 130304007577771) (lf 112160655638556) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 8265042165009354391606) (lf 130305886822541) (lf 130305886822541)) (node (lf 843855) (lf 1130494776001740822) (lf 843855) (lf 843855))) (node (node (lf 7600842271574581133446) (lf 918834388870463542) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 8412634117704157593628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112082825364) (lf 1008923970718318650) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056413) (lf 1130514569895690302) (lf 2056413) (lf 2056413))) (node (node (lf 32437673631771) (lf 125351842578443) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926223028272) (lf 123158187999296) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 1026930673317609544) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 8191291192222633558024) (lf 3195173) (lf 3195173))) (node (node (lf 3422871587) (lf 7516667928) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 1116987273641410604) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 126451354222682) (lf 7986798663) (lf 7986798663)) (node (lf 3277151) (lf 855785094202769428) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3309935) (lf 999881586957139990) (lf 286739)) (node (lf 15369281699) (lf 963882476215304216) (lf 15369281699) (lf 15369281699)) (node (lf 128107132035209) (lf 7896161321232462676012) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738633) (lf 138002266234954) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 1138746) (lf 1044949475108126800) (lf 1155211)) (node (lf 385063) (lf 774704904928591900) (lf 385063) (lf 385063)) (node (lf 14966972619) (lf 963870382929657910) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 1130517866014703642) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1008892085552283676) (lf 16711622839) (lf 16711622839)) (node (lf 6510272585) (lf 7822338327135587500096) (lf 6510272585) (lf 6510272585)) (node (lf 3293443) (lf 7231790284410349322248) (lf 3293443) (lf 3293443))) (node (node (lf 10537361557) (lf 475160) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 117661971955796) (lf 14161633475) (lf 14161633475)) (node (lf 6510338141) (lf 1008918473831350348) (lf 6510338141) (lf 6510338141)) (node (lf 3522871) (lf 828744804203675660) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3391869) (lf 828753601907441700) (lf 1597587)) (node (lf 1035923583015338118) (lf 117653784674328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263389532354) (lf 8486529189186280128556) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315742763) (lf 1130525561388253192) (lf 7315742763) (lf 7315742763))) (node (node (lf 7526974222789667537028) (lf 1106032) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 918820090991296540) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 900825483422728250) (lf 123709085556881) (lf 123709085556881)) (node (lf 974935) (lf 1130511269750145062) (lf 974935) (lf 974935))) (node (node (lf 10182981044251920580612) (lf 116555346771979) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094124061) (lf 126455380754476) (lf 4094124061) (lf 4094124061)) (node (lf 12691792315561036808216) (lf 105560230543424) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3293453) (lf 828753600028393480) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 954857684640038936) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 868442) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 116555749474388) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 828755799320117260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 109960491499544) (lf 1044936279760633894) (lf 13221568645)) (node (lf 26941055131685) (lf 1035953265466703896) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 7379562420672666271798) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 1130525561656688652) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 94564040146955) (lf 1302673) (lf 1302673)) (node (lf 12013838485) (lf 864776897476165660) (lf 12013838485) (lf 12013838485)) (node (lf 14430134419) (lf 109958276907066) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185273) (lf 138000521019440) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 118209782145171) (lf 123151745499147) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 13690830906) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869853) (lf 963880277460566088) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 7231979435594699227144) (lf 3277079) (lf 3277079))) (node (node (lf 15101075613) (lf 1008906378532012056) (lf 15101075613) (lf 15101075613)) (node (lf 8412670172895966150788) (lf 16643981418) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 1026938369899003990) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 936825693676290060) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40133852209157) (lf 918820095219302428) (lf 8560145030894435418160) (lf 40133852209157)) (node (lf 130304007577765) (lf 125354795368476) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 9150485880549023481910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584161873) (lf 1130507970141470742) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957261) (lf 100064887128118) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 9150503880653881835548) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054855) (lf 7516930106) (lf 6376054855) (lf 6376054855)) (node (lf 140754267504860) (lf 1130525565414785092) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 50031738740763) (lf 136348770959466) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575601) (lf 136352327729216) (lf 12953575601) (lf 12953575601)) (node (lf 6510338135) (lf 9150620998433449492552) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 6051198665889813790732) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 963875879145439256) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 8265006130714777223212) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 123152819372128) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375461) (lf 936830091722801172) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 828755800259641370) (lf 1106053)) (node (lf 15369281669) (lf 1035940071326973976) (lf 15369281669) (lf 15369281669)) (node (lf 127556839309448) (lf 954857686519414828) (lf 127556839309448) (lf 127556839309448)) (node (lf 13282196226605860044872) (lf 1130485978969063432) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1155085) (lf 13422911560) (lf 1044939574134489150) (lf 1155085)) (node (lf 12819243183) (lf 7084369465202851627036) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 100062672404534) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 1130500274499485732) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 963880280480464968) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 9150611967044938924060) (lf 34638710399003) (lf 34638710399003)) (node (lf 5839069209) (lf 7896161332227578953792) (lf 5839069209) (lf 5839069209)) (node (lf 3547567) (lf 7010438362724686807048) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 14362001432) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336097181763) (lf 126458065109076) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321437) (lf 1026932872340865100) (lf 15101321437) (lf 15101321437)) (node (lf 3506491) (lf 6125012663782550487052) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3539325) (lf 7010555471708161441828) (lf 872488965)) (node (lf 1400875) (lf 117654858416152) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 1035922479409578028) (lf 112163810721930) (lf 112163810721930)) (node (lf 13355929156955920744490) (lf 1130485979237498892) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 139275) (lf 16644137080) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 1008892084880883740) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 1008911876090232890) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986667575) (lf 1130525563401519142) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 116557561593940) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 12214288438) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 1035933474928508992) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 7674611221371986198536) (lf 3244303) (lf 3244303))) (node (node (lf 1826975) (lf 1026915279751708696) (lf 1826975) (lf 1826975)) (node (lf 125907840344261) (lf 126458870415456) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 1035944469642133588) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 8191120057635816423436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 117657073008664) (lf 1044926379994955814) (lf 11074183301)) (node (lf 24741897609229) (lf 126451354222616) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 8265006136212335362102) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584178279) (lf 1130500273425743892) (lf 7584178279) (lf 7584178279))) (node (node (lf 1433739) (lf 1035922481624170540) (lf 1433739) (lf 1433739)) (node (lf 101167016476820) (lf 900805693421453340) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241820741) (lf 1035940071326974010) (lf 6241820741) (lf 6241820741)) (node (lf 136905708339384) (lf 138001461477438) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 963870385950048390) (lf 9329000538) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864796144030826654) (lf 15301640250) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 963880278936961096) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 882780298453483528) (lf 3195163) (lf 3195163))) (node (node (lf 123158188507292) (lf 1116992771199516696) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217785703672605851654) (lf 8264961094718503436332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1044961022799544484) (lf 1035945569556414550) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227993) (lf 7010438369321756573716) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9740205143286557491204) (lf 85767946993675) (lf 104465953243198) (lf 9740205143286557491204)) (node (lf 1062946280693907596) (lf 136349911810076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465227) (lf 8486421108292781178934) (lf 5436465227) (lf 5436465227)) (node (lf 13577312604388730732592) (lf 1130525562327777302) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731940489) (lf 9060433978) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 954848890426392604) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 1117018059967332410) (lf 122609976631447) (lf 122609976631447)) (node (lf 210014640521278) (lf 1130517869235929162) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87421711769747) (lf 85765799510040) (lf 87421711769747) (lf 87421711769747)) (node (lf 17248559281) (lf 123158724870216) (lf 17248559281) (lf 17248559281)) (node (lf 6376087631) (lf 954875277229064268) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 828743704692031500) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 105560632983576) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 7822320301741961707564) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108013067185963174) (lf 125351842627684) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3228009) (lf 828747003898052630) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 6494019608349008805910) (lf 155653)) (node (lf 8338730055520019054755) (lf 109957203165208) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 9150485875051465343020) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 136347495825514) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 109960827576454) (lf 85771236016156) (lf 909834889216999492) (lf 109960827576454)) (node (lf 3288719399) (lf 7527046286976412385308) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 954863183674900534) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1130496975293464602) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 9329000506) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 963856089681149980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254360342678) (lf 7822320312737077985344) (lf 135254360342678) (lf 135254360342678)) (node (lf 3162371) (lf 6051162634893771505672) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 963856087935844376) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 136352864600136) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340878) (lf 8265105227498765598796) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178801) (lf 7674512144379207122956) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3424633) (lf 8191120065332397817882) (lf 1204359)) (node (lf 10847144912193109417990) (lf 116554273030168) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 963864885371519020) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020816129425608) (lf 1130500272620437512) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95118293082253) (lf 15033491552) (lf 1044946171204288582) (lf 95118293082253)) (node (lf 62126769446957) (lf 819740900128636956) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 1008906379606097974) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958549) (lf 1130517866685792292) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 109960491827272) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455804051498) (lf 109962706092076) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120868937) (lf 9150539929242110165056) (lf 8120868937) (lf 8120868937)) (node (lf 3260681) (lf 6272586614173472079880) (lf 3260681) (lf 3260681))) (node (node (lf 990878240020267148) (lf 917528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 125358687682646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821457) (lf 963886874530332756) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 693631313126834188) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 85771235328024) (lf 828759099599880230) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 7114276888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 954863182198292534) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742765) (lf 1130500272888872972) (lf 7315742765) (lf 7315742765))) (node (node (lf 385035) (lf 864785690750451723) (lf 385035) (lf 385035)) (node (lf 1499315) (lf 1116978477548388380) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 1116998268757737530) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 138000118366250) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1008923970718318603) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 125356540198966) (lf 4362592287) (lf 4362592287)) (node (lf 12765570287955624935450) (lf 918844282260521032) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195157) (lf 8191147077034557440008) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 100059450884120) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 15301689444) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 1026938369496268886) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195211) (lf 855785093665898508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 7516389387) (lf 936849888971980842) (lf 188423)) (node (lf 90673421238057828838834188) (lf 10469457948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 7822320307239519846454) (lf 121510062301325) (lf 121510062301325)) (node (lf 925743) (lf 1130525562193559572) (lf 925743) (lf 925743))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 7822338307344378200092) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 116555749425210) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711431637323710524) (lf 138003608961118) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1677910025) (lf 123152819290123) (lf 1677910025) (lf 1677910025)) (node (lf 1441187619047702576) (lf 109964048269376) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 1117002666804461640) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 936823494653034504) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 6040272920) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 1035922479140782124) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 123152819290202) (lf 7047274535) (lf 7047274535)) (node (lf 3473755) (lf 828753600833699860) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3162479) (lf 7674701301061115166742) (lf 155659)) (node (lf 1315106069256880132) (lf 109958679560216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107132035269) (lf 918828889097732140) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755017) (lf 137999850315814) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 221195) (lf 12214951990) (lf 122058139484230) (lf 221195)) (node (lf 4228243499) (lf 8264916049926136627228) (lf 4228243499) (lf 4228243499)) (node (lf 778319) (lf 8265105215404137693238) (lf 778319) (lf 778319)) (node (lf 2023651) (lf 1130511268944838682) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 954868683179196480) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 1116978477548650524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167561) (lf 8412616123096857378880) (lf 5839167561) (lf 5839167561)) (node (lf 3227907) (lf 7453115184498247565320) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 85769423388696) (lf 51129237020685) (lf 51129237020685)) (node (lf 13624713411) (lf 13691076684) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 112157702963276) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326257) (lf 6051207673089068548108) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3187075) (lf 999900282681540634) (lf 1335435)) (node (lf 127005875298467) (lf 116555346771992) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1008900881645305900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 137997836664840) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552835717) (lf 1106026) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491191824) (lf 9150404801462079504412) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085573321) (lf 1035927976967716918) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 101166210785318) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 1117004867103031372) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834533905444192282) (lf 11543461932) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510157849) (lf 963875880487796800) (lf 6510157849) (lf 6510157849)) (node (lf 3195149) (lf 6272631650169745866760) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 864785690750451736) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 15033172058) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 963886875604074580) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 8560027917512914272268) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 94567060045848) (lf 909828290939273254) (lf 9463472261)) (node (lf 94569476931722) (lf 123152416636952) (lf 94569476931722) (lf 94569476931722)) (node (lf 59928551661581) (lf 1035927976698921014) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 137998105100300) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 954857688331354156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 7896071240443822080028) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1008916274136809530) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 138001058758704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84023517438318590189256710) (lf 117656804786262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96111964126363120197550110) (lf 136351656640566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321755) (lf 954873079279550536) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 936849886690279432) (lf 3162391) (lf 3162391))) (node (node (lf 15101075615) (lf 954863182198259736) (lf 15101075615) (lf 15101075615)) (node (lf 7822338331541218279556) (lf 15435956326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 1008923971389489238) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 7453340366678639755276) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 819740897712504843) (lf 936849889374634032) (lf 1237127)) (node (lf 95119232770189) (lf 116558702215196) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 8412616117599299239990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521123394619293742) (lf 1130496975025029142) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 1187857) (lf 100061598367755) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 8486421093999130017820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990909030104334484) (lf 1117010363385823290) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105581) (lf 1130517868430622782) (lf 2105581) (lf 2105581))) (node (node (lf 32437539397651) (lf 126453166194790) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223011888) (lf 126456722931776) (lf 175926223011888) (lf 175926223011888)) (node (lf 1826911) (lf 1026930673720262728) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8560226073697495678984) (lf 3162407) (lf 3162407))) (node (node (lf 6644097059) (lf 136347495383064) (lf 6644097059) (lf 6644097059)) (node (lf 5436416071) (lf 7379562415175108132908) (lf 5436416071) (lf 5436416071)) (node (lf 7986798631) (lf 7517061210) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 936849887495585812) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 1044917583901933590) (lf 548883)) (node (lf 11611185285) (lf 112156226453528) (lf 11611185285) (lf 11611185285)) (node (lf 127557309112516) (lf 954857685043019820) (lf 127557309112516) (lf 127557309112516)) (node (lf 66528037642313) (lf 138003608412254) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269899) (lf 12885426187) (lf 882809985267433534) (lf 1269899)) (node (lf 516143) (lf 774704905331245084) (lf 516143) (lf 516143)) (node (lf 122059751022794) (lf 963870383332311094) (lf 122059751022794) (lf 122059751022794)) (node (lf 2056403) (lf 1130525562596212762) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1026926274868150283) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 1008892085954936860) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967255) (lf 8265060184905422045248) (lf 8120967255) (lf 8120967255)) (node (lf 3318163) (lf 666607516339306504) (lf 3318163) (lf 3318163))) (node (node (lf 10537361549) (lf 12885426200) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 14227816532) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1008918474234003532) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 7231799293808627335180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3416479) (lf 7010528450110397169700) (lf 1597603)) (node (lf 1035927981061849222) (lf 1008923970718318616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 1026915280154820652) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7181459531) (lf 1130531058946473992) (lf 7181459531) (lf 7181459531))) (node (node (lf 7527046280383705464964) (lf 1138800) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 954848888547131420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 954868679756480570) (lf 123709085524113) (lf 123709085524113)) (node (lf 974903) (lf 137999849930790) (lf 974903) (lf 974903))) (node (node (lf 10537312403) (lf 116557561544788) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 11543593004) (lf 4362575917) (lf 4362575917)) (node (lf 12691900401952093700120) (lf 1008911876761583680) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3326221) (lf 747672309632122888) (lf 3326221) (lf 3326221))) (node (node (lf 1302683) (lf 963864884028997656) (lf 1302683) (lf 1302683)) (node (lf 125907840311491) (lf 917594) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 8486511196778003169364) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 7010528436916257636364) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 116557292929048) (lf 909818389160575014) (lf 10000375941)) (node (lf 33538393350187) (lf 125351439925272) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 7822284278442500816950) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 1130485979774369812) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 94567328858156) (lf 1433745) (lf 1433745)) (node (lf 12416491669) (lf 864776897878818844) (lf 12416491669) (lf 12416491669)) (node (lf 963886882651390098) (lf 109958679560250) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140754200477928) (lf 1130514568956166192) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 118209782210711) (lf 123154631229530) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550638) (lf 14227767354) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510321749) (lf 8265105225299742343240) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 855758700689211400) (lf 3293463) (lf 3293463))) (node (node (lf 15101075601) (lf 1026920777309929496) (lf 15101075601) (lf 15101075601)) (node (lf 8412670172896167501956) (lf 16643981424) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307497435301) (lf 1026938370301657174) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391829) (lf 1044912086343794700) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9739988966106397196292) (lf 954848891969896476) (lf 882802288686039088) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 126454307012636) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 918834385582129206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161841) (lf 137998776188950) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473609) (lf 100063074762763) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 954848888949997596) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054807) (lf 123152416636986) (lf 6376054807) (lf 6376054807)) (node (lf 974943) (lf 138002265882694) (lf 974943) (lf 974943))) (node (node (lf 85231410240267290920763402) (lf 136348770959472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248559295) (lf 112163608428616) (lf 17248559295) (lf 17248559295)) (node (lf 53332690001951) (lf 109958679838792) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 6124985642184786214924) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 1008911876090232856) (lf 11476967587) (lf 11476967587)) (node (lf 4899528713) (lf 8412580083304722071596) (lf 4899528713) (lf 4899528713)) (node (lf 135255501365474) (lf 1117015860944175200) (lf 135255501365474) (lf 135255501365474)) (node (lf 3391845) (lf 999880487445512212) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 7010528444612839030810) (lf 1138821)) (node (lf 1026915284114751620) (lf 112157300195352) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557309112456) (lf 9150539918246993887276) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835916005) (lf 1130488177992351752) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42334217805837) (lf 14227767307) (lf 936856480001867844) (lf 42334217805837)) (node (lf 11745452199) (lf 7379517370382741323804) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 1116992771199811638) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 1130507971080994852) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 963880280748900424) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 1035913683316555804) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120885273) (lf 8265096213702441074752) (lf 8120885273) (lf 8120885273)) (node (lf 3383707) (lf 7231799291609604079624) (lf 3383707) (lf 3383707))) (node (node (lf 10537312397) (lf 15033171992) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 14227947604) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 1026932872743518284) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522875) (lf 6272586616372495335436) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 8560081973902582349860) (lf 1409359877)) (node (lf 58827831877675) (lf 117655261069336) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 1035922479812231212) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941613) (lf 1130488178260787212) (lf 1941613) (lf 1941613))) (node (node (lf 253969) (lf 819749693805658123) (lf 253969) (lf 253969)) (node (lf 105564995960976) (lf 1026906483658801180) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322190992) (lf 1026926274868150330) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130791) (lf 1130500274902138922) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 1117009265149542484) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244535) (lf 105565330604086) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 105560633327680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 7010555456314998652936) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1035922479140667416) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 15033253984) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1035944470044786772) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 8560054939110678544396) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 9328869400) (lf 8560199068592405823526) (lf 13221666949)) (node (lf 59926403964941) (lf 7517061144) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 8486367065097252634678) (lf 130305886871693) (lf 130305886871693)) (node (lf 925803) (lf 1130507970007253012) (lf 925803) (lf 925803))) (node (node (lf 1695883) (lf 94565113888779) (lf 1695883) (lf 1695883)) (node (lf 11946721428) (lf 8265042150715703230492) (lf 11946721428) (lf 11946721428)) (node (lf 5704818709) (lf 112157300195386) (lf 5704818709) (lf 5704818709)) (node (lf 140754200363192) (lf 16845832262) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 963870386419851398) (lf 9329049690) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015575691422) (lf 15435874362) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820701) (lf 9150548940839411433544) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 7674728314962298044424) (lf 3277083) (lf 3277083))) (node (node (lf 1008911880251736208) (lf 105557411708952) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217821732469624815622) (lf 864785690750566444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062975421309026468) (lf 9150621006130030886998) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277145) (lf 6272586620770541846548) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205143287027277830) (lf 1026906483658555403) (lf 936853188446388286) (lf 9740205143287027277830)) (node (lf 1062944631225090188) (lf 6715389547731715719196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465223) (lf 918834386655871030) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 1130531059885998102) (lf 958547) (lf 958547))) (node (node (lf 1187981) (lf 9328869434) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 9150539909450900865052) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 126450951569466) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018081) (lf 1130525565817438282) (lf 17249018081) (lf 17249018081))) (node (node (lf 711654513434574986) (lf 864776894657298456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620231119024) (lf 125357748158536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6376087583) (lf 8265096220299510841420) (lf 6376087583) (lf 6376087583)) (node (lf 3244331) (lf 7010429357724455305228) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 1116998268757737496) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 7896107278036934131756) (lf 44535120437257) (lf 44535120437257)) (node (lf 135255501365414) (lf 1117018059967430756) (lf 135255501365414) (lf 135255501365414)) (node (lf 3309929) (lf 6272631657866327261206) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 855785094336987158) (lf 286725)) (node (lf 1351717) (lf 1008916274136809496) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 918828888023990316) (lf 5436416009) (lf 5436416009)) (node (lf 57731273498697) (lf 137998105485324) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 109960827576452) (lf 1116978478823964700) (lf 936856486981271620) (lf 109960827576452)) (node (lf 4228259887) (lf 7822194192156302082076) (lf 4228259887) (lf 4228259887)) (node (lf 647243) (lf 954863184077553718) (lf 647243) (lf 647243)) (node (lf 679987) (lf 1130500273828397082) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 7516667911) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 9150548916650155622428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830145686) (lf 7896107289032050409536) (lf 135254830145686) (lf 135254830145686)) (node (lf 3187075) (lf 6272523563778688778248) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 85767946993688) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 116561923440716) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926440472734) (lf 8412679180088710447180) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211569) (lf 8191020978444014092300) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3449251) (lf 828759098794573850) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1008922871206674456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 963864885774172204) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 138001058430984) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112710479126669) (lf 15301959780) (lf 999913472794427462) (lf 112710479126669)) (node (lf 62126769446929) (lf 8264961085922410414108) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 8486529194683838267446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 1130525563267301412) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 112159514902604) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051482) (lf 112161729380396) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5704851481) (lf 963875879414054976) (lf 5704851481) (lf 5704851481)) (node (lf 3293449) (lf 828747002958528520) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 16643981336) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 126458199326806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 8265105231896812109908) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 7453178237092054122508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 1105944) (lf 855785095410728998) (lf 4630618117)) (node (lf 96218878664867) (lf 136347495645208) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 963870381587251254) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 138001058463756) (lf 7584194661) (lf 7584194661))) (node (node (lf 647179) (lf 900814492802809900) (lf 647179) (lf 647179)) (node (lf 1466531) (lf 7379562406379015110684) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 918844280247222330) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 1130514568553513002) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836387863) (lf 1035945568885194763) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576148527) (lf 126456051843126) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765561280206010400794) (lf 7896161336625625464904) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227925) (lf 855785093397463048) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 864791188308672536) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 15301738596) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304034852) (lf 117654858448982) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244363) (lf 882806691430170636) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 136348502523928) (lf 1044936280029069354) (lf 319495)) (node (lf 97318390292645) (lf 105563585773596) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 7896107283534492270646) (lf 130306155323533) (lf 130306155323533)) (node (lf 876647) (lf 1130488178931875862) (lf 876647) (lf 876647))) (node (node (lf 1695903) (lf 100059450884107) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 7896125283639350624284) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960574963908) (lf 1117009263874179130) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105595) (lf 1130511271360757822) (lf 2105595) (lf 2105595))) (node (node (lf 1677893641) (lf 1117015862219309152) (lf 1677893641) (lf 1677893641)) (node (lf 175926223028284) (lf 112163071557696) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 9150593976835685220424) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 999873890375745544) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 125351036928024) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 94565114003500) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 1117018059967332442) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 6494019607249497178132) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3244399) (lf 882787995034877974) (lf 286731)) (node (lf 11611185315) (lf 1117002666804314136) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 918828889500385324) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642341) (lf 138000118751274) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 352267) (lf 475143) (lf 127555697705030) (lf 352267)) (node (lf 385067) (lf 8412490002516081475612) (lf 385067) (lf 385067)) (node (lf 14027448523) (lf 8412679167994082541622) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 137999044624410) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 963875882433953856) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 8412724189696705167388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885333) (lf 900825485704495168) (lf 8120885333) (lf 8120885333)) (node (lf 3252619) (lf 7674476113383164837896) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020038606860) (lf 1116978477548142616) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161584323) (lf 13691125836) (lf 14161584323) (lf 14161584323)) (node (lf 122609909481630) (lf 1117004865827717196) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359031) (lf 6272568601973985820684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3219847) (lf 7453340374375221149722) (lf 1597579)) (node (lf 127005875364007) (lf 116555749425176) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 1008900882047959084) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080077512) (lf 1130514566271811592) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112711552966797) (lf 868363) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678096) (lf 864776894657544220) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556937) (lf 1035927977370370102) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 138001058676774) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 963886877550231636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575931) (lf 123156845821996) (lf 4362575931) (lf 4362575931)) (node (lf 8120967193) (lf 963875880890449984) (lf 8120967193) (lf 8120967193)) (node (lf 3244301) (lf 6493992579054663139336) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 900814488306286616) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 15301640282) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 9150548947436481200212) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 94567328481304) (lf 936849888703545382) (lf 10000343173)) (node (lf 95668988559498) (lf 123152819290136) (lf 95668988559498) (lf 95668988559498)) (node (lf 100344827939109294114947084) (lf 100062672142390) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 1130514566540247052) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 963864887317676076) (lf 1187979) (lf 1187979)) (node (lf 12416606373) (lf 8265006121918684200988) (lf 12416606373) (lf 12416606373)) (node (lf 14295916691) (lf 1026930672914726970) (lf 14295916691) (lf 14295916691)) (node (lf 141303956299961) (lf 1130507971886301232) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84023517546404981246148614) (lf 117655261069323) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691372719) (lf 12885426234) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869909) (lf 954873079682203720) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 999900281473581064) (lf 3211543) (lf 3211543))) (node (node (lf 12953297041) (lf 963870381587218456) (lf 12953297041) (lf 12953297041)) (node (lf 8412634141899923931268) (lf 136354877866086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 1008923971792142422) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211601) (lf 7453367388276404027404) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 819740903416971292) (lf 7453340386469849055280) (lf 1368199)) (node (lf 130303739125901) (lf 10469720092) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 900819988146356278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194665) (lf 1130500273559961622) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140957193) (lf 100064886997046) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 918820093004709916) (lf 105015777091763) (lf 105015777091763)) (node (lf 120960574849172) (lf 126450683035706) (lf 120960574849172) (lf 120960574849172)) (node (lf 2105565) (lf 1130525565012131902) (lf 2105565) (lf 2105565))) (node (node (lf 50029725442067) (lf 7517061131) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 12885770304) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034775) (lf 9150611991234194735176) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 3422904355) (lf 900825483422728216) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874311) (lf 7822284272944942678060) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1035951066711900256) (lf 6912794663) (lf 6912794663)) (node (lf 3408225) (lf 7674701299961603538964) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 6272640667264605274138) (lf 548899)) (node (lf 15369347237) (lf 1008918473160097816) (lf 15369347237) (lf 15369347237)) (node (lf 114362699776136) (lf 8265096202707324796972) (lf 114362699776136) (lf 114362699776136)) (node (lf 13282160193960349040712) (lf 1130480481410842632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1400971) (lf 12886040640) (lf 936853181466984510) (lf 1400971)) (node (lf 11879702699) (lf 9150359765465805717532) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 9150548930943806783542) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1130494776941264932) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 105560230330379) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 8486529180390187106332) (lf 16711688377) (lf 16711688377)) (node (lf 6510272537) (lf 8412634137495366893632) (lf 6510272537) (lf 6510272537)) (node (lf 3350935) (lf 7674512142180183867400) (lf 3350935) (lf 3350935))) (node (node (lf 14832345243) (lf 13422362648) (lf 14832345243) (lf 14832345243)) (node (lf 1017928978064244931) (lf 123159530176596) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1585320401457348688) (lf 9150593979034708475980) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 675616914617319436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 765702101304426532) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 1026938369496236056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927853687049044106) (lf 1026915280557473836) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7181459499) (lf 666609718516678668) (lf 7181459499) (lf 7181459499))) (node (node (lf 7527046286980976582794) (lf 16644104312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995961004) (lf 963856087936090140) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322191048) (lf 963875879145439290) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798679) (lf 1130514568285077542) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 116557293158484) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 11543642156) (lf 4362575901) (lf 4362575901)) (node (lf 12691900407449786056728) (lf 1026926275271098432) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3162383) (lf 7674593206973476683784) (lf 3162383) (lf 3162383))) (node (node (lf 1302679) (lf 94564040146968) (lf 1302679) (lf 1302679)) (node (lf 125908377182403) (lf 16643981402) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 1008922871877861460) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7231889365801174908940) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 116557561364504) (lf 936839987327451174) (lf 11074117765)) (node (lf 26941055131661) (lf 125351842578456) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 7896071254737473241142) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 1130494775867523092) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 1008900880973791243) (lf 1695889) (lf 1695889)) (node (lf 12349489316) (lf 7527172387765978988572) (lf 12349489316) (lf 12349489316)) (node (lf 1744981) (lf 1117002666804314170) (lf 1744981) (lf 1744981)) (node (lf 1153058410315186360) (lf 1130517867491098672) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 819742003734659206) (lf 125351037190155) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935550622) (lf 737338) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510321741) (lf 8412679177889687191624) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 7674701293364533772296) (lf 3326231) (lf 3326231))) (node (node (lf 105563720745104) (lf 100062672109592) (lf 105563720745104) (lf 105563720745104)) (node (lf 56630687899719) (lf 819749694074175532) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040516) (lf 9150611998930776129622) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490133) (lf 7674755338759085572108) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 963856091224653852) (lf 936845484885590064) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 10469851164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898083468) (lf 8265060179407863906358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7583965233) (lf 1130514567211335702) (lf 7583965233) (lf 7583965233))) (node (node (lf 5435957257) (lf 105557411708939) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 8265096193911231774748) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839052823) (lf 123152819290170) (lf 5839052823) (lf 5839052823)) (node (lf 974911) (lf 138002668585030) (lf 974911) (lf 974911))) (node (node (lf 85232590831888008332066826) (lf 774704900767711256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526449) (lf 116561655005256) (lf 12953526449) (lf 12953526449)) (node (lf 6510338079) (lf 1117002666804641864) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 6272559594774731063308) (lf 3326247) (lf 3326247))) (node (node (lf 12013838499) (lf 1026926274868150296) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 864785693971841068) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108013067185963174) (lf 1035953266137808996) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424613) (lf 7674755343157132083220) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7231889373497756303386) (lf 1204357)) (node (lf 1368103) (lf 112157702848536) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 963864884297777196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608659657) (lf 1130493675550572552) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 80999653353768227677749252) (lf 14362402902) (lf 999906875724578884) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 7527091322972686172188) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192777) (lf 8412724203990356328502) (lf 62128917192777) (lf 62128917192777)) (node (lf 1126035161941164210) (lf 1130511269615927332) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403111059) (lf 109960491647048) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 1035913683719208988) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510256201) (lf 8412670166292385923136) (lf 6510256201) (lf 6510256201)) (node (lf 3178761) (lf 675614715594063880) (lf 3178761) (lf 3178761))) (node (node (lf 14832345237) (lf 15301640216) (lf 14832345237) (lf 14832345237)) (node (lf 55530505183301) (lf 14227996756) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321425) (lf 9150611993433217990732) (lf 15101321425) (lf 15101321425)) (node (lf 3277119) (lf 828747003226963980) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 855774093852000292) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1117010363385823256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 94565517049900) (lf 1679437) (lf 1679437)) (node (lf 7584194667) (lf 1130493675819008012) (lf 7584194667) (lf 7584194667))) (node (node (lf 385041) (lf 819749699509993516) (lf 385041) (lf 385041)) (node (lf 105564995944592) (lf 1035913683047759900) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 1035933474257109050) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130775) (lf 138001058709546) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 117656804606038) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244511) (lf 109963377180726) (lf 35738356244511) (lf 35738356244511)) (node (lf 50033349713947) (lf 7896125307828606435400) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 7231916385199915925512) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 94565113888792) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 15033303136) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 116555749605460) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 7010555458514021908492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 123154362794008) (lf 7010555475006696325162) (lf 13221798021)) (node (lf 26941055082509) (lf 136347495825432) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 864791191127326774) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584178255) (lf 137998641971220) (lf 7584178255) (lf 7584178255))) (node (node (lf 1302663) (lf 94567328989228) (lf 1302663) (lf 1302663)) (node (lf 12349374612) (lf 900805694495195164) (lf 12349374612) (lf 12349374612)) (node (lf 102762974726246480931749908) (lf 963886874261880890) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 138002266783818) (lf 893021) (lf 893021))) (node (node (lf 7896026205551422750854) (lf 136348770959450) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 868410) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1008916274136957000) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 8191237149027105013768) (lf 3293467) (lf 3293467))) (node (node (lf 123158188507280) (lf 109955995090968) (lf 123158188507280) (lf 123158188507280)) (node (lf 98531217821735768226848774) (lf 918828887084318764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062977070777794724) (lf 117655261233238) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342681) (lf 7453178241490100633620) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79174032212100) (lf 85769020735499) (lf 999903583229689918) (lf 79174032212100)) (node (lf 1062946280693858444) (lf 774704901707366428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 7896161326730020814902) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 1130493676758532122) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 126452897726522) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 963856088204754972) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254830145746) (lf 126451354222650) (lf 135254830145746) (lf 135254830145746)) (node (lf 17249018049) (lf 1130525566220091472) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871888846986) (lf 900805692213133336) (lf 86871888846986) (lf 86871888846986)) (node (lf 1597507) (lf 126457259802696) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 954875278302806092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 918844280247222296) (lf 15235080355) (lf 15235080355)) (node (lf 7047028805) (lf 8265042159511796252716) (lf 7047028805) (lf 7047028805)) (node (lf 135255434215590) (lf 126451354255462) (lf 135255434215590) (lf 135255434215590)) (node (lf 3342697) (lf 6493992586751244533782) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p35129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f603380691d6947ee047828923f6120433b8dff1bd633fc11e82ab0f0a1c1c39b876d019a47dc0b98e80a3f73ae477b91f709161dd438a87bf07b60f7c1c284f11df6124c2c751f9a2ee3b928fbc1e90445460e0499182a3eb06740eb51f3870a13e41f051f18062093a8f7c067044245cc0f18ebd23db0a7c12751eb89163b4a8e9c639070a14f421851b994b6199c52e51b7811e095c07891d2855b46dc8cf917923720ab475f51e98ea2052a766c481091a3b2486a8eca9c8f043c08a91911d090ab676691b72372467c15081b906b20d741708303055a391a8eec075000a052a874c05121d1475e07c848123b930ae8eb80cc855b39c403791e90352045403280f104ae0d7c147808f23d630ac0758479019a1cdc39d87070e1e1e143a882ad02a219dc77184911dca13e476e4c2b81ae042c0ea8ee30b1619dc7728c2b0ae230ba8f5c09911be18e476f51e98d2e3a248c9819305b1479e3968787905e1e1a766d1b91d994796027807ea37b026424780eaa3730a848c351b7854201bc8dc81f3237a06e48db51cda39a033269ec81f0ea134ee69e86671a75478e4d1865d134947863a891df903e1cea8e6c73d2397445c0a551b7854203f48dc8057012646dc037835906ba03ac1af83032352473412891caa3bb033433b91d78e7e0ab43c5c7150f15472e8eb91c92396477486a849323be06a473c8e770cee18e468081731bd9477e7498e910cee18e45e851dda3b63a540d88e66a3b706a40d68e7aa3af475c76651d980120f6a8ebd1d108f207cc03786930d16474c07c80f523ae388c76490e90bea08ca8ebc0f500de01fc70e91cf091e43bc71791d58c722eca8e9c28922de01940348e74a3a302340478e84a39f03e407a8e30a39b1a5c8e382d8a3973a1c0d48e6ea3933a140d48e6ca38f024c0ce9168a38b20b43a651c380ea03348b5d16b0e3d470627c8150a37f0a8403791bd85ea08c23aec8110eb946e634b91b905ea0b5a74fce9f1c3e0fac75051bb847a199c5ae51b98542459a8dbc1fb049d46d62f083e0a3670dbc8d8c2f506a946be170835f234d46b61428067019a45bc39d835f0e1e0d543b882e1044146ae0d4814aa35306548c951a78552448c11051a5905a1db28d1d195233d4686417875aa33f1ba413d827f012e0a7c8cd519d84fe466e0fa824ea33320b43db456f88fa01a40d680cd0e6e1cec383870f0f9a1eec250856f07b1465e3ad882f0e7146560dc829b06e60d628c9c09502fd46460df8356a31f045c0ab518d8ea620443b9518b829601d48c4c74d105a1c7a8c3d175062206e41ac5185905e1d128bcc09722f1460e22a8438a213026488451818e2a1dd28bfc04d00fd200e41a8802a2fb0bdc0ab517b8eea033438a873ea2f30a7c125517785ee45d61b88354a2e302548b8517383d208828b8c11f030545be154916d819a1e148b5c82d0e6d45a602a80b0a2cf06e41ae516581a603541ae516380de0a848b0c1f30461205e03782a103e608ca38cc719102d457e02990d0a2bb040c03f4357812a060a1aac35701ca0d528adc0e706b145661dc87938ace139a38dc71b0f2507f60fe81ff0d3d455e31086d48f471e8c1b340a7814e11da8aac8210e3b1c7441e91538d521bea3f7c2c505b1165e37285970fde20ca8a8c6c106261b628a7c6c10dfe0c5436c514da21a00da8a5c7a30e3a20f48a3514983ea015c10e51438996450a8a3c6b50df545162658569228704fc27451418f461e3e41f878e8fdf20d43f7513f82920bb23f0c7e1107e1d8289ec1250d3d44ee02d821ca2731f9c3f8879aa26f20fc3f05135806200cc2dd42a7854e0db2899c29d0491130637e86d4896f12dc06b84c0a263175c37884e6a25f007c01983cca25b0a7c124512b80d6041403f51298dde15840ed81d903720df2893c6fd0db9449688e8f6d07e63d92891c76d105a1e12890c0d301ae162a88fc0d701ce076288ec40507da3da288dc06b02060202000c009000a000423e83ed09ee0f640a691198f7a445e4088752a22b06ec2c5511381ba038c01b51118d46171c887c6e50fee209c41b510d83ee07e434f510b813238cc884c4930879441e35f8584a20b040c0db81d6a207047426a51018ac611ca87fc68d0d32140a87ec49121f706ec2c350f98dfe1b7287bc6bd0db543d608181b703b143ce08190f180d601fa877d0d50b3543b608b8142a1d7158c23b41e181a2037c0ee41db83c2034c0ed50e980d6104c04150e78cae1bca872c59f21c7124425f50e18c5e18a435e86d90dce1a7a86fc06b0822020a86ec10906ee0af286dc7b721b320b43e645078a0e1a3c28050d78b4a168c37945998b3a1664379459b9c5e14f471945898376075c0ec87010b361bca21ac099071a10d22c2c58901ce161286ac1bb0b3e434e248858aa1a301ac083840f010110d6229848f0869433e3728365106620d43d250cd8436084c01b50cb8cae1a54864c56b0de5431e2a884250c8615062a086e50fc2431641f8830a1871a8436685c32183208c3fac8350fe942fe34a90bd8cae42ee2b186f28af715ec2438548a17315342a144b5895a12d407550b7907e20f2661c69915ab1a3c2fa4ac395aa0cbc19b8ac295ab2b541998cc2a16b13342678036a16342c4859c64517a142c610b8b36a15f192c152867aa15b0b0c19e832f0649) (ReplayFast.packedGroup 6 0x9a41255215a42a0332951c7390199465e19080cd232e05d2950c745025d4a7e75e83211d9d4a7604b9176a53703fc15a5299812e099c12651bf83e646fa94bc06301de027c03b92958e461cba949c11502954a46190823ea51f01bc3ca528d837e0a6c1ac528b811e08fa385c6a10e154a260b381651ca94a1e197834106c94a16374827f04fa4a0e14b824ea50321043cbc8350f2d49fe035804f22b949f608482bca4f71f4c3d08734a4f31dfc399c7ed0e6549de14c82bca4e303fc13882b4a4db024c07f8271244148e68ca8e868f4f20943d3521d840e0b728bbc1fb053a093a8b5c77f00321fb43894e7d8df239ea4d1c29904611f8e36686e5104620d441947a3819a45ac03b479585324582385c6a90d991a0e91c8eaa8afb21042bdc8350fc505fe5af817f16de0d04197857b1692471c3ca883f0f4515ee73e88b1036a060c08c8b5f02fe2dbc1a0857d0af639740b189a28af70b844588e7d036a060c087801f23522d7c0bf8b6f065e0d042be8145176622bc45686970d1646541ac80d505020a8418583670f4a1eb441a87af0f2e1f8c421832700fe1a1c341857b0df606c42bc870b248e39140778e249cfb2d7c0bf8b6f06823a2c8ca81b906aa0d6474382e105020a7c1508e81243a0a945e8417f9cfa05fc74583711d1105fe2be88ad116206d40c1817f003e04640e789a300fe05940b18e189cfb15f40a28b5f0d2e1a2c19d8349169249b41844825904e20922bec57d24e1382639f80cc8afb2d7c5d9926d24ea46541b8917706aa0bd47378e09062639ac5e98e7d0d5218042be52759d1645c4739526d86820d249368b6ea4e704ac16c52719ce249be8b88e888fab20d43ea526d86222d22932c24f1d81498e1af926524c549ae33b8d00a43b019c74291d103d248748b952698df23a52933c36f1d1149961a4834118bd498e1a18c4ea4c31acc2b986faa4bf121c775525b812a496a92ec1bf06b9496e126824b006203941ab5259836a46a2926c605218545c60de9170a4930254924524b812a00ec01e8e491cba492608c81990301471e1618349064d1c7607e91c68afb0a8c19d86cd0e1620842be871c8e8b1d144178720a4672cd48e5c65d166d470674286391d21166e2cd8e1ca35b05cc2be8e949c8f01947658ec51c8e06c48e0519183860bdc1ae517d823246428b4c0d301b245a2877c06d038645f23b9c10303ad19ae8e580670e7a1dcc066866b044d1de641687789d333a649198e428e1f14142c7470780ce0a24066873b0e1e1dc439b87070f0a43ba385c70b2471461e04b829f0496093c12881e3235943be8b991f705c219841aa8ecd86be0aba385d24b22ee0a240dc918706e2035406d80e9053e0d540eb82e1030a3b34385919f015e46a421c9249249a03d48e78e231c3a43bc8ea52499c5e03d49264ecd8182031c2408487091a122c7668e2d24921c1c39592551df6435477e52558872472421f803b01411c2e1b8835505c2461c14f80e901b6019c144870b087a48ec019919123a2033439d870f0ee2495292bc1e90bde089a92ac06722e608942f78ec48e170dc41aa82e1230e0a7c03382890e1638bc76380f5011e03348ef9172a46f207c3b8470b830a0dc41aa82e1230e0a7c07481b922ee019c144925523521c2c31c924d01ea473c70e90ef17651c2e7368e47246e1c2a92ac091030a06e40338289249e033439d870f0ea21dc492a8e6d1c8e1c2c0c99252a4ab019c1449172a4a739b472c8e2324a305840a5524f81ea03c470b524da3a2019c066873b0e1e1dc48b98e6d1c8e1c2c7634e9984be095c74c524b80d606e41b8810303ae01fc907801f06ad1c8e40f8722a493019c14487370eda033433591f6a45f019c9175239a2ee48e2922c6391d6d490e07d807ea4730ab491c8ea9053e48b291cc2ad1cd6023c1569239051206e48c3837101aa0384074835505c2490c9229249248e12042468eb921aa3aea924c1a91d02464c0c98e5702c6478a923c065019a47840a85245a4823ad2921c0f501e238848bf8e40a473043c08a9238a48313c427c858f1d7548fe07c80cca47b20fc3ca523b81ea03c48e791831c2d48e68c88e80a393026421c8e4d08aa3bda69dcd390cc234ea385c09123923a1406687390e761c2c387875b0ea205dc0a8853d09e2163c7655237a2f203b407c80f501e23b247118e4303720dc4035804d0102024c05a84af03bd1e1e3bd8787055539f6349868b0bee39f433a85e51bfd48d627a8dc6a467094c71f5231809e446a917c03d00e948b634b868b0372461c185835ca4573adc2f78ef4a3cf479c0515229905e1cb28b6d16d0555489e74085ef1d1d489607c90d51d71431634486e5218a206a41ec83d0df5488e3509153107b1b94862883ca443015c058521f811e019c0f491f7243b090490dc76f243320bc3bd51dfa3be1dc290bc06723ed485639b882d0e55484e32e8cfca42337ac67f8171163d483e375804d009e0692906c03b0e2a01e4111871f002e1c1c3db83daa307123c8c151d9890e122c77a47178f82033438b87408e2b1db43ba87070e2a1c7c3df91d8a4171c3c904c73b0199481e8e7828923a23a147628ec91c46122c33b8deb19fe05cc902c0cd0e6e1cec383870f0e3e1eec8ecd1d900f1480e1c080cd07b61cec900c81f0f7547fe3ba87ed0f7d)) (q (ReplayFast.packedGroup 6 0x4b9c74f825122d2392c59d84729d3f06d4172929d23a208fc12181e71d4e18e474f520581be0394172823906764a740db879501a61ba404d827d240a073415a520581be0b9411c833b253a06dc3ca86e9013609f41fa81b505ca4a748e8848b034e018c14a80cd0e7a20443cf873b103e1eec11c80d301ca037c97185e107be15e490247958d2e1a2c3ca82d506114bc624582e5036a039c07280df01b24b7421e92bb071a3a32977c43f08714bb61f8816100ed4bae21f84a0a5d305840a652d19cda38ec734916903ce4b42973c0e701a6036421c80b31c9e14f472951dd85ca4a7414a848b047206d48e881a701a6039406f805d00aa390c95a8e4a96770e3421e434d85ca4a7496d8b3b25ba06d4172929d23a2122c0d38063052a033439c882f0ef60c841a6823f04a24b9a1a6cb3b25ba0c840da82e5253a474424581a700c60a54066873d10221e7c11c80d301ca037c0f1829504620b848ee834ca5cf08e4972c0d301ca0ae2971c237056a0b841af834ca56b018c066873d10221e7c39d881f0f761ce4417877b07d60e041ed85e1046608dc0f182e1047e4ad41a652e19cf639947298115030e05d296fc1f103de194486252dd85ca4a740da92d7a38205fa218c63908614b3e18d90c49677122c0da82e5253a47440d380e701ca037c06c8063084210e421e845316763b0c14a92bb01992cee01a86f916754aee39d881f0f760dfc01a806307d64af41ed4b3b836a0b9494e91d10916069c031828d019a1cec40f87bb01ca037c0dd92bd1675481603183df07b613c41c28585167545860dd81b91ddd34ce8d98ee487171c8c3e8423984720e2c0dc8ece8deb0ce48624429851a0c8400a801702f210a4122438b847206ec1c4c6f91db109660319204847306d4172929d23a2069c03182ad236e34cc0dd8e8b1c223b0477781b7259e39cc06681150e7208e441786390a7a1d6c3bd87c502f205dc217843106460c742af86f5002e0e2c1c48259048134ce96781bb05ca0ab494e91b71a6606d48e881a700c6033439b873d105a20443c2879f0df24aec7658321069a0b848b08ea704a60aa2699c063036a0b94156929d236e34cc8e881a725ae4b6c31c92cf019a1cec40f87bb259e1be433381bb1677039c06c80631dfa10f477c837f071a2cea967c48d259d4b5e0bf92d725b706ec96cc6f91d954b5e1908b5ea59f122c0dd8ef89a674a748e881a703763a2c7088ec11dde06dc6998e73019a045439c882f0eb61dec3e282390c7214f4218838902ee10bc00b817907160cdc2af86f504820c8c12cc259218908e60d38d33019a1cec40f87bb04720b8477484f9248d47a640f91e8a5933bbc0e28e72a57f1cdc0665221a3063baa8dbd2c3050e3b028bdd1d11d0a07a41744d3389123ba2620c293052a3ac2104c03f04112cee95f8ef28e7f17bc8fb47338bde4afa389c63919e10b960db82e485d345ec11142e585ca06ec73d80e50df248b473942e58d2e1a2c0a292cf05ca0ba419d830f0e261cfc0dd82e70df23b9476c837718b21ccc620473fa59e0b9417482e7028a1a5c345833b061e1c4c03180f50df206ec04682910e7e3b2c1908b3a8e7f069c07380e501b2093c125803504a210f48b784871df91c4e0da83638df24aea174c1b525b63a2c967814501ca06ec96c82e525ba3b6c17481b51d1602349328145034e03940318293091a0d8c958871304461dd43f6873f0f7e033496480ef1dd6392429e92a51a6634ee31c8ec086c70a4c03180f5019a1cdc39d882d103e1e143b882af0446196c2f08d3a85d306d4745808d034e034c07280d900c607241bb92b101ea0a14246916f04a2092c76091b704a639249108e9c85cb05140da80e525ae06ec172922d1d150b96072814525ae4b6496792db0526499404681a700c60b9477680f708fe033439d881f0ee21c4c11142e5a5ba0ba41729265022a018c38982230eea1fb43df92c91dd6121429e8362a593039c06c843d1dd20dfc27c848907c11c4e2f78ee886c7384404681a700c61cfc389875f019a05dc07a8185066e4b241b180190f4a0e241c5881d906a207434452dda4ca069c031829304421dd43f6875502ca4a4a96dc14501ca48b296cd22d1ddd4b5e96781450d2e1a2c19d82e7061e4b52399c08d0522039406c8063064205c4765824f04964a940f182511ca60884077803b013e1ccc3ba52d586822cea969c1e906424b46128823ea57706ec74a4c478686311a65cc3432575316662c834919714b3e0dd8ebb01ca051491692cd8df23ac2962c06325894b2e32e8caea593034c06c80390076010472492c91dcd499607280d903c607a493252c988c602ca03ec06300f94b1e27885910b094b1601f8074a5870a341418ecea58318e477e51b5807600f472092491cad3a7e07380d900c601c4751843d1d420dfc1c684f91d3e0f6211cc0e701ca037c06c8eeb087a3ba401a837f09f246d411c516181ca037c8b052bf87d60f6a95ec5e1046547761af82bca317018c8ee87ed0eea088400980072315477603187270eaa47728efd1df04494aee1a08c48a573034c07282bca56f0d2447b52b586be4ace12882b4a5633b3c1738e6ea55f0a6c92e52ad822e0b62955c73f047e1dfe3f6877ea5533a6c75e919b812e466a94cc1f525314a9e07484be8f831e843e052a58126) (q (ReplayFast.packedGroup 6 0x207c39587cd0f764bd41568ecf1dd215bc77692f124414b8612b92e0a5eb123404681ad094a4b7c39986f9051e018c066873b103e1eec39b882d0f9a02dc14c8ec326023bb48d98ee2a5d74bac21d52f184ae123c970d2ef2609482e06b82bc8e674b7c90586f90e6603d407780f724420a6c9834733a5be129490586f9013203a421e838d06fe0a0424681ad011a018c066873b103e1eec399829b26164bd42f786828e67018c7748eb10e663b9a905d2df0df2482c07a80ef01ee48848ca9306a417129437c828f25be12340d6808d00c6033439b873b105a207c3e692e124164c2a341c6831d5d482e3b887bb051e026405b85710ade482c21a848f087210f4014837f01d64bc425986670cc237ca985cee91d6a1c1c76952e1891a02340d684a50df20a3c03180cd0e76207c3b887bb0e6e20b43e692df016e3b0c9709301816e15bc76ecee906b20dbc76e52e1a4163bda91ac0b71c8f3ac47238358a4230b841ae4ec381323b0a905c28f016e018c75c8eed03d217bc1ae82e1044d46461c680ff08ed3b0e247810d246a10f22b7c06307e202642bc857107b212841bf843f0875129637c84a5253a4c2476044a58df24b7c04c848d035a02342b784a501d20a0414f8297087a3ba47588ecf071a17bc07a92e11dcd12962b792df016e4b442528c4105120a4c1ac8eab1c8f0dbc75744a58132093c01a843b087e10f4247824b04a21a2c34985ff091a06b40468063019a1cdc416872b0f9a4c1498080af0ae2391c90884a51d7217bc77b4e478cba19849098171163915be37c92df091a06b404680631d523b04149856f25a2482c723456f9d520a4c76292df013203a421c843d087e0dfc1c6856f1d85391e3a880b706ba0b847238e6d23223afa983d2f323063b5a968c099016e03b407a80ef01ee4b44127802701d6123c76b92a51ca14c1601d80a2a60339447208e4d07e24bf62f78258a5bf14f424681ad011a4bf49808ec70df23bac150829b25be4c1a981c4f102b94c0697e853d26094b7e07a92dea5fb14f49808ec7051e12340d6808d00c64bf406680f51daa465498152fd8a7a4c04763828f016e1cec40f87710df23bac1ae82e125fa3adc984d19505594c0629e848d035a023498080f501de3b549528e4ea60f3adc3838ed4a60b0a7c981c6f91dd54c06031809722ee093c75b81e305264bfe91582e8a5fb018c8b952f988f6018c1c292f8a5f7018c97cc3f107b54bde1b78ee48e27018c8bb824f1d7607d414887131d4d4bd6031848924164bc2979c0f501de3912978c0630f761dc41ed83eb23ee3aca761c1ad011a018c9688ec51d8603bc01d848907d60b9617280cca5cf1f3425152e187d6096296fd1951da94b761ec92db89e2056295ec06303c6005c0f483db257a3ada91ac02901d545ae1299232a2d3465476c479581fa03aa2b7c08d01ee0fc42b74713819a00fc172c73b0e4601e205bc1b5016e03bc07b82e51c7a3a4c8c192dc85cb02dc07b80ef01ce06e40dd916b239245a417287951dde3bf419087128f2b0b948b480b701de03dc073916b239206e491a8cf10df21e5291ac2e501ce02dc07b916b22d203bc8e481bb037206dc3458695064239cc77586390a0648d2172c2e5037606e494e92b4a2d302dc07780f701ce45ac8e481bb03723ba48ee916b03760b9405b80ef01ee4a7476281b91dd20c840db91690c7205944f4516b837606e40db80b701ee03bc172929d22d64ad496f832119e218e496d91dca5bf1a5434585091dde39cc7768e4909f2460c3ca8dc6a2d706ec0dc80b701ee03bc07a922125b6477429e916b1db14b6e37c92719ca6460c77f516b85ca4a7405b80ef01ee06ec96881b924420c840db9169022a02fc0da91d101ca0e1429e8e530c7245ac753926d039249c2910ceef1dda392429e9220a2d345a471d91831cf14b467658e431d9214f48c18ec6a2d7018c01f81e722d60912964c32102f14b068d98ebea5771be496052b5a5b23b02902c741019902de05b81b9037639f28eec6f91df9474e2a983210c7214f429f8429048609142168e150dee0ce496f51699cf614f473b4e9f8df23be259dc295167539f677c8e4b8df23ba205bc1b505ca4a748e881a700c6122c05b8e8525e20a3c06647958c723baa236c65d19e502de3ca80b705ca4a743458695037206ec8b08ec108da39cc28484f91dd618e429e8dc696770a3c7604795816e122c0da82e5253a47440d38063028a070c9648ec1051e033439c882f0f8a11b48e98eea88db06d4172929d23a2122c0d38063016e3b0414780cd01ce039406f80d9047310f495d838d1dcd02de2458239036a0b9494e91d1034e037c031833b052a033439c882f0eb61dec97881b703760d3405b846d02ea4b640098113022a08fc72a82510f2a1c74734825b1c7511b6172929d06424b6a1a6d1d1069a05e408a8e7c869b0c8496c40b7830a06d4172929d23a2122c0d38063052a033497881bb036e0d3439d881f0f761ce4417877b0eb608e40b892d9167645a472580b704a208fc74f81e71cd102de07380d301b21bac37480b1016e008c02c843d08d945a69368e4b8df24b8259dc0df01ca034c0d382e5036a4a748e8823909160a5403180cd25e206dc0dd92d9256a0d3439d881f0f761ce4417877b0676039c06c86eb0dd21e5490291dd25a2) (ReplayFast.packedGroup 6 0x20b440f872b0f9a1eec0f68ef1008205bc75a84291da615048e48257014515061fe84a08853026421e838d005210e437482991d8603ac07f90ea82df095404c80bf092610f41c680b70b1610e421f837f0b1e13c4104828d011a06ac03180cd0e6e20b43e6873b103e1eec0f68ef100821ce441787090e5616440f4801902de495420384a083db018c0f64255817e09542148ef5017e0954214847b0ed110a6241847d21aa3bea12ac209051a06ac0468063019a1ce4417875b0ef61f1412a81ef1de90956104828d011a06ac03180cd0e76207c3dd8739105e1f143bd875b064202fc2b680b703de384c12a858f09e20fd41ec877b0eb6023400a8017070e05d4122823f0aa60ce4319854084ab0824146808d0356018c0668739105e1d6c3bd87c503de384c37a806f0e76207c3dd8737105a1f3419080bf0ada03a42488efb07e24af4122823f04a210a476a876d04aa19dc1ed84a3070e431a214c0d701d20ae20f8c591094d07be190828d0356023429f853b085218e42168245120a090c21f86510026079c0f881ef04a21bdc0ba8185067202748628e071c16015c05c46f584120a3404681ab00c6033439c882f0f8a1dec3ad83210d261a2c2ff86f51c1b48ac67fd21319fd1bd634586930bfe0c8414681ab011a14fc29d84290c7210b41228cfd0486194400981e903e207bc2f581751c1a1bd2750c06307e20f6496384a0841306ac05f808d041202642498439087a10fc01a838d1d4e3acc127824d052e09442458ed31de2120402091c923ce3a82759cec508fa43547644ea7816e124c2c784f1013210f41c6837f005200d419d80631dca45dc1278c41052e033439d881f0f763acc7538eb49d67018c1ec83e107d617bc7594ee58926026421e837f00c63b1470a87bb103e1cec14a80cc8413476414a81ab017e023403180cd0e6e1cec416881f0f9a1eec104929d1d8e3b14751c3851d46385605b80631c293a8e1c2929d00c6124476483f10ce34be41ec84f10b0a164433084a684130a540d580bf0ce2108c75180bf0356023475a829500c6033410480e11d4f025c39d881f0ee21cdc4168785052a02dc0318ed31d420944126803103c6088417082e702ae39d2750c295055619dc3b4d0d51ded082604b824b049e09440f181f50e6e20b43b482091d413a8e04b8295011a06ac03180cd0e76207c3b887bb016e38fc75b922b044608940f1801705c20b9c12783e11cee03849814e3f811a018c066873b103e1eec05b83850ade34cc0748e158b1e13c40f64d33812e1cdc41687690496093c12881e303ea082474b456f870a025c03180cd0e76207c3dd80b70bde0f84278858f01d2093c0f182e88847025c0468063019a0a5c94c82610496093c12881e30ade3bd439c882f0e121cdc416872b011a018c7508e4d007e108a2b7c08d00c6033439c882f0e121cdc416872b1a6600fc47f8eb71c820e142b748ff80c623fa699c739105e1c2439b882d0e5602340318ea31c7e0e1401d856f8ade027a338c295011a06ac03180cd0e76207c3dd8ec71d523b1405b8063070a17bc1f092f909e23b24248858e894b0b9c8c542e3850e0a4475541ed87ea0f6205fc4a5017e3be40f6867103d63bbc17191f923b50b8e171828f0916023403181e911ff17bc17441eb8ce202340d5832103d519c607780f724e107ae14781eb1df2122c04c8063019a1cdc416872b0ce23b6412c876d1dfe460c24792e11ca51db633b86671a0119c60f58ef909160a3c03180cd0e6e20b439d881f0f761dc4338806f0e7220bc3bd87cd016e0a647618eff0eda4bec2f0823303c6199c122476d851e02641bf80170876091421f865d094519c61478ef9091602dc03186930d163aec2ff81e90bde089c47f83df05c20b9c278815d1cf507b625280bf1df2122c04c808d1d9645dc75d82930bde1db40f68eef035619c23b6c4a51d9602fc07a92d1052e3b62338c1eb04b23be20f5cef907d60fc477984351dfd02fe252808d1dfa07ac07a80ef1db2394c8ca8eef04c23b2c31c8321017e0a6486e8ee4817f03d476c80ef1ca6098476580bf1d7607a4122877d103e1dc433887338cc23402338c0bf00c647da2f6cebb0d261a2c77c85e98bfe0d862f78cfc84c30a5c95241eb894a3bf424381eb1dde07b4765863904c20b8e75d8d330559098625281ed1d9602340b482611db21c1c8d68b5e84c302dc14d92f706b107b605b8063012e45dc14f91791d76093c1ae835904a20a4c0f182e106be08843b6882d0f0a0aa48b441eb894a121c046806303560a540668739105e1d6c3bd87c503d64a7476586390642474c122801302e907ae2528487011a06ac0318295019a1ce4417877b1d7607ac7658639064207a412241eb894a3aec243808d0356018c14a80cd0a7614fc70a87331db209843388ef9090e02340d58295019a1cec40f87710f761a4c34583850bde17fc17483e1044a484c0f581ed0d764b3a130c097052a033439d881f0ee21cdc41687851c2a0abc8b6836104a209340f181f505d2088475385ed0bd20b8c13090c48e67025c39c882f0e121cdc416872b094a02340318297254a092c1278e5304a2078c01d8423a60a027c211856f82de0062252c7330df2129407780f726124882252c4a525be1ccc37c828f013212340d6808d00c6033439b873b105a)))) (q (q (ReplayFast.packedGroup 6 0x33439b882d0e3e01e400382e882df05bc7788ee89de710c42158ec1088a09847244ef182de3a7a772c6f91d7538fe76282610496393412880a28e670a4406b80dd011a10fc22084451de2393413080591d8a4b4c05a434d80c638fa0b7c0bf011a018c349868b08fa0fc40b78c410bfe0d347778eb1035a17bc0668de90e6e1cec32e882d103e1f343dd84a70ae61c4a1a6c16f18820fc423e80bf011a05a405b80630356033439c873b105e207c3ad87bb0e2613c40848733013210f4014803301d60a5c0ac834c8e671cec40f87bb0e7220bc3e2847d017e023439992fb245617bc2158ebf88621114720cea904c23902399c38523b91c4e1ec83df06fe0e14723922a82df0fc423e80bf011a018c349868b02de3bbc75881ad188217fc2f780cd1bd21cdc39d865d105a207c3e687bb094e15cc1ef44239c920984760416f87e211f424b808d016e018c0d58c41092a033439b882d0f9a108c278871301c603740ac816f006616449754713811a06ac03180cd0e7220bc3ad80e901ba02fc0b4834d0e26093c27c81e311fe39aa211c73b103e1eec39c882f0eb61cdc41687cd0356035c06e83f108fa02fc04680b700c60f641bf8015087605dc21f8185094216440ec416f81ae038c34b868b02ba077c1bb8306817f02fc0b7842301ea03dc3b691950de9108e39984230ed202fa399cebf1dca0ab43994ee5a32a1cca75fc4230e6646543384ea782e62d82338c6930d1619c47694733884605bc7744433819a47840a64423817e05bc399843308460ab43b6442388661ccc21180bf011a018c2458e151c0e1eec40f873b019a05cc86a868b0d2617fc75c85ef19fd38fe00480788edb435477644338e6602fc05b84230b1616442c784f102de0234031847d07e210cc94e82ad1d823b3c1478677094e1f443e9881f0f421eec3a083df019a05cc3b6443387e211f439980bf016e108c2c585910b1e13c404680631c0e38fc0b980cd03e210ca71fc68b0d2617fc71f8ebe8e6702fc0b78edd0e6602dc05f84230b1610a40b78ea700c6108c05f80b70b1e13c42c585910e660fc423e808d070a0f643db87bb105a207c3e6873b094e12842128665019a05cc4828edf8212382a759c5e11d651cce0b780bf0e663b7686a91951dd9385624580b70b1e13c40318e1506fe0e14723922b07ea0f7a723c099087938562458e148e6705bc39985ef232a3ac2399c063084602fc05b858f09e2162c2c8816f07e2391c219848b0d161a4c2ff808d0e663afe24592131d670f7c86d84a68867122c39b873b105a207c3e687bb09420f641ef843f06fe10cc9154e4787e205bc211848b0d161a4c2ff80bf016e162c2c8858f09e20234031838507b21edc3dd882d103e1f3439d84a708861cce0b980cd05020a4c91a44438cc233fa211c16f017e1a4c34584231dd208242218ed3055a19c633b85ff0bd72f343338bd0888702dc074816f1dba108e0b780bf09221a4c34584231dda110c1568eb90bfe17bc5e5865d1799110e05b80e902de02fc24884231dda0d641b78ee2884705bc05f849308f215b4046806307e2108c14786710e660ab47758e111d9e14ec31c86771a0205cc18e80cd0e6e1cec416881f0f9a1eec25192f9088617ac41e4733817e12443388423051e0fc42498479011a05a403186930d1617fc723863903e203340b987329c8f02dc0318ed5245647ea0f8c73b103e1eec39b882d0f9a0fc4031838525f20f642f784f11d56161433b81f08ce305bc05f84931c8e19c477591b31dbd19c63388423051e035c074808d0c723acc399c73319f93ace2f092f90f720ae441782510ef6090a338c0bf092605bc3388ea7a32a3baa338c479011a02fc211828f00c605cc066873b103e1eec39b882d0f9a0fc41c286709c8f05bc05f8423092603a405b8ea71c8e3bac1ac836f1dbd391e34586930bfe05bc07480b70c7233f42f78e469d4f05bc05f8423051e124c23c80e9011a02dc0318173019a1cec40f87bb0ee248d40f485ef25f2089c9088eea884705bc2118ea7253a0ab47604ea7817e124421183f1092611e407480dd02d21a4c34585ff19a2092c1288e1302e633fc71fc5ef0eda3aaa709ce07011a018c71f8ed50cee45b2703c28905263aaa668c06300e23af475485ef240d108e0b78423253a4b04760442382de02fc24984910d261a2c2ff84231c1a33447038261232a3b02703c16f232a3922668c6eb0dd2026c222847319ba199c66d442382de02fc23c80e9011a02dc0b9817119a207b421182611d820d641b78ebe884702fc24984791c86108c7204cd1817e124c23c8ec71d6e108e149842283db00ec1c2844501421cbc396881f105e1eec3e78ea082df02fc0b780f703da1da2627c639189d08262488ef683db02fc0b780ef01ee381c04980f50dea17a419080ed016e01c4349868b0412382c0f685ff230610e475c84590bde0fd420b8cd09c1701bc14c80ea841302fc24982089c0f435472841eda1aa3bec31c81ec8deb435476b45e9a1aa095672882611d9108260b780f701de03d405f84911df63b5c72882611d920c8431c8b5e83df1d6c3bd87c503dd07b6349868b0bd23ae20b7c16f03da02fc240876883db122c0b7c0bf016e0954249858b0b22163c2788099087a0e341bf8439087e082414681ab011a018c06687370e76) (ReplayFast.packedGroup 6 0xc720b7c48102de05ac23682ad0ce118ce1a082ae88db11b40b786331dd24a740b780bf1d8a19dc1908cf28c6711b405f86930d1617fc1c3446d82d63b4c0b7c16b017e1a4c345816f055a17fc1c386831d5617bc32e8de882df05ac0b783f1017e02dc0318633253a11b431b91ad0b1e162c33b838709e2164475946378c664a7459d80bf02d611b40b783f1011a018c06687370e7220b441787cd0f8a18dc76086770862257425192ef1dd518de319929d1676023403180cd0e7220bc3ad8737105a1f3438f80bf02d611b40b783f1016e18dc1908cd08c6f19dc25386f90b22162c765463382d605bc05f808d00c61a4c3458c410bfe18cc06681ab070e3b3a319c68b0d2617fc05b873b103e1eec38984f10b1e0c8c1c3c6770d050c8e1c48ece863b0234031816b2586033439d881f0f761ce4417875b047602fc05b929f11f605e40878015022a0f6496d8e6e82df05ac05f816f253a0ab4236831d035646b476084930cee3bac31c8dec863b02fc0b5816f253a0ab42368b3b07e2023403180cd0e6e1ce439d882d105e207c38f87cd0eb61eec3cf8cd106420c8c18e8e110cee37b425384a30c6e18cc333855725f60f7c35983872189334605f808d00c605e4002807888db4a7c236479f9d823af433b8ded0df2199c76592f909263b1a0f8ced909f239ba0b7c3f102d602fc349868b0bfe381c0f881ab0d0619dc0b78ece8d0737b43338dea82df018c755816f0bde1c520f8c16b1c0e03a404680b700c603343cf873b103e1dc40f8835d05c2495c34141f182d6381c3cf808d00c6033434586930bfe0fc47098cd11d763ac4249832103e23832709c16b1c0e4b34668c08d25f91e7e0b580e901ba05a424b83f119a2092c1278251006a023403180cd0e6e20b43e6879f1cfa384c24a4e7d87e210ec21f8e4b8cee128a668c68b0d2617fc668479f9d564aa40f288fe83db03a406e824f0496078c12891a682df02dc074835d05c203748f78eaa82d702dc0b7816b03da1e7c24687698ed23be23cfc1ed08f20a64241848908523b0c8ec44299dfe3bec214858a83db11e423e847b218e162c2148ef482d705ac0f681ab232a3b748d641eda32a07b40b5816f053201bc05f80b704121e7c37c91d28f3f3bb40868ec322d203aa104c2091cf907b68ca81ec84730334217873883db05ac0b78299253a02fc04680b700c608e459d80cd0e7220bc3e281ed0df20fd4751423982d605bc94e808d00c608e459d80cd0f3e3bb42488eee8f3f1ce441787c502d605bc94e80bf011a476c0f58491092610c477d423982d605bc14c929d017e023405b80631676033439c882f0f8a1be40f6cec11dda3b0c2188eea82d705bc14c806f017e023405b879f047206ac8ca8109235a03ac049809911fa3ba47248eeb02d607b211cd1950f3e05bc11c8e4b23a63ba28b4d1691dd5474e94e80bf016e3be42c584291d8a0c846788ef38c723bd2725ce4b04731e7c0b7929d017e023405b806307e208e459d80cd0e7220bc3e28ea31d823bbc218858b08523baa751c73b103e1eec39c882f0f8a1d6c0b7929d017e023405b806303d6163c2c584f108520f647518015259107ae05f808d1d9607ac2188efc84731e7c0b78299253a01bc05f808d00c62cec0668739105e1f1437c8ec108623bac04c82388f3f46543cf4431870a10c23cfc79f1dd205bc94e879f017e3b1476dc32108db11b4678479f82de02fc04680b700c60fc43cf81ab035246b473984931dd60e1477987c7103e1eec76d479f82de4a7459d80bf011a018c06691d30e7220bc3e2879f1dde124c77583851de51e7e0b7929d1676023403180cd0e7a20443cf873b103e1eec39c882f0ef61d6c8e980d7053201bc05f91db064205e400a801325f608fc2f0825125c5476e94e8ecb09263a8e39d881f0f761cdc41687cd253a3a8c76351d387e205bc05f808d016e018c066873b103e1eec37c91db1db7474c76d51db8ada1a2c34a85091ce613e46e3866707bd474e14c806f05f6268c11b80310bc2057c27883dea35b06ac0d68eee82df46540b75177a3be03328b4c0971a76256a86dceb11d7f1a4c34590da82df05bc75880bf0d261a2c86d8ee882df05bc75f916909161da28b4c48b1d3d3afe75f816f22d206ac04680631882033439d881f0f7638543b45169817e1a4c345849104123ae486dc5ff1c993afe7728ea1817e1a4c34585ff1d3e39362f78de90cba37aa1a6c6f91dfd05be240834d1d6205bc05f80b71c9a163c2c584f10b223ba4349868b07e21c4c2f785ff0f6e37a4416865d0f9a129a726c0bf011a124c7748eeb0bde0e1497c8ef30f7210be41787c4869b12040b7842f18820d3271fc097052e03aa1a6c0b70b1e13c404681ab00c6033439d881f0f761c4c39c882f0f8a1cdc41687cd0e3e162c2c88407094210fc1a68ef50e67026421c434d817e02341a68445086239341308ec48e27018c1f88712885f06ac0b780bf011a018c2498c41019a1cdc39c873b105a20bc40f87cd0f8a1eec2178eb51d6e0e1475f8ea0885f02340d58063019a1ce441787c50ef61cdc416872b092603a406e80bf21b60fc477a8733085e10ac31c80091c7d436e04681ab00c6033439c882f0f8a1dec39b882d0e3e124c05f90db1dea1ccc1a6842aa1b702340d592fca18f11fc77c4ef180c6)) (q (ReplayFast.packedGroup 6 0x1a2c34985ff23b202fc3ad8e911d0217bc2b7834b19fd15be04880bf1d0e03d42b7926899e739d46798e5e9a673adc73b8e6119e70b9c0b0918a99df02fc05b868b0d2a1c3c1044cd1816e46a497947a3870a120c04882e3012a02dc0c18119021e45c403180cd0e6e1ce439d882d105e207c38f87090ea21dc434187a318b339ac72b924125d11e8e04a80b703060464087917100c607a400c803d1caa0b9c8b94683812a02dc0c1811922e2396473686831d511dd696191b71d7919c633880631cb239b4764803d25d91a0e0b0922e885302fc0bf80b700c610a47459275012a060c9258033023239740b08683011e0a3c31c8eeb087a3ba423c848f092619c47768eef07e206c43d14683885211b414b8ec0885302dc37586e908521dd494e82990d0631643ad8497013210e421e91911c151dd621480bf016e1dd46688099087a3a3c019818299a31dd46208429017e05fc05b895d0d060a5c77991711d8e39b40d78753812a02dc0c18119021e45c405f817f00c6024424386391d523964736816105ce052c3a988110e7a0334077877ba352390a3bacc41085202fc05b80630ef6163c2788cd1013210f401a803306fe0d5c740922709160f843df87ed0eea4a0c05f806323ee3a12668c429016e1dec2c784f118821a2c34a8cd122e21412668d1d9017e018c7408e910eb617bc1c2929907c239fc3df81e50fda1dd4111477b885202fc05b877b013210f4019835724d11dee21480bf02fe02dc39f8683052e4aec96c475b817e4b5a214c4290eb603a4071929d18b245c406e80b7030600c434b868b0ef5316605f817f016e3a4c76191c08eb702fc21488ff01d203740bf80b70eb63a3c0c18031049e3b1431c8ef51d863bda47fc0e901ba02fc0bf80b70922124c7498efb030618e4018824f1d911d6e21480e9016e1d6c761834c8eb702fc1048c4101d203740bf80b70eb645c40c18031021e0464127831d01de4b6431c91a91c9d1d6e23c80e901ba02fc0bf8e811d2247040488261049e38f40f180ef11fd10a623c80e301ba02fc05b806301ee1d6c214820918b24a7414a895d22e2060c018810f02323b1473a8e5f011e058406689a30e760b848f44c59817e1d6c214820918823162214c0e901ba02fc0bf84931de610a262cc0f708f203a406e80b700c625748b881830062043c08c824f1d8a3ad473a8e5f011e0b9c0b091cc863b11e405f817f00c60c7404780cd0e76207c3a886391d6e39dc3cf8e60863b11e407480dd00c601c418e8ea91cda024417380cd23c2494a4aec0bf1d1d1d6e34b868b0eb645c433580e301ba02dc0c180310ef703a44d190dd061119ae07480dd016e060c018824f0232043c8b880bf02fe1dec249866b11f706bc73b87c58c7239b2335c295017e05fc33587690bde49123cfc2e724a119ae07b847901d20374031816b1d6e0c7473b866b1cc11dee8b880e901ba02dc0c18031049e046408780f70df202fc104829500c63b2c75d8e7b1cca19ae04781e905ce058433547698bde3aa23adc0bf02fe1d6c94e87688eb702fc14a83f101ee11e40bf8e810bde1d6c3b4d1c1092649a23adc0bf00c609849068e3c8e7f02fc934471389f24ba237ac2911d511a0e04a8183004a04240754671817e02dc07780f71ca246a4749463389f24ba473145e987b212368cc871e88db02fc05b8e8b1d82095604a8254885302fc05b8e8f04aa3b1218ec0bf016e3a447638255a3e2060a104c1af036639ec8b88e9482d7018c048871725f102fe05f816b01ea082423691950413095405b80bf02d603d407780f704120c74724918323aa3baa191ceb10d261a2c2ff8ee90bde37a218ec0bf1db609560b580f501ee095437a832284ab05ac07780f70bd2108c12a929d25b109560b580ef1c8203dc2f48ea084131a4c3458ed71dda095419086f919e23bfc31c86671df633bc24984290bfd07ae12b8be282df32e462c416b82d605bc246848b0ed105ae0b581eb055a02fc349868b1766199c2ff8bb083db018c0f641eb817e07ac1048edb1dd108260f5816f0c6e0234031831d02d6082494e91b7019a1ce441787c50e6e20b439580bf0c663bb42188eeb0132460c24792e11c9118ce0f580bf1db508fe278858e83d7082494e8ec504124a740b78ec91d8218dc0468063063a05ac8db80cd0e7220bc3e290d50df207aa104c16f0c6e0c7404680631882033439b87390e7620b4417881f0f0a1d6c3bd87710ce21a0c77480bf02de08246208637011a0c846788179002608fc12b91c9248a02fc031863323ed1a0e3388ee90ce23ad40b78637011a018c62080cd0e6e20b43c2831d017e1c4c34186338cce19843198cf08e2719c47624683812e033439b882d0f0a45dc17482e103c632e41268251055119c60b78637011a018c62080cd0e76207c3b886710d060c8439f8eb08d071a2c34985ff017e33c43338cee8ce31a2c34985ff188205bc31b831d017e023403186711d623b0404b85ef1bd20ba40f1865d049a09448b6467182de18dc04680631882033439d881f0f7619c475486831c2a3b92341c0e91a6519c634586930bfe02fc726463783561db48d6431d82d602fc18e846d9da60ab475f8eaa863b05ac769816b1d9e06ac0468063052a033439d881f0f7605bc236929d063911b676b83230922385218ecebd07ea) (q (ReplayFast.packedGroup 6 0x32b418f831b0a7e14ec37b86350c6243120b7c16f189233a41bb89e5029239c205fc0bf25ae0d34036834b055a44121a5c06d0d2e1a2c1a5443da1b617bc31c8cfd02e22c7421cd20f00fd0e2631c85ec869b02dc349868b1c4238a471783210c7217fc1b08e2c86970ddc18381ed83da055a156d20f22b907c6036815903db007c8ae40bfa3a202dc7118ec7090e3aa4033806d017e07c406692b521aa07b476441f1816e388c2438ea900ce0414036873b103e1eec76283850ed20f6c1f083e309e2020400f8158810f014c04341ed81e6390c064c04d248502fe05f828d05163ac205fc6f51d8102de0f89195016e0ab40f840b783e202dc1c48099017e45c40c18033087a03a491640bf871202641a5834d017a03240f880bf016e3a0474384391d0a0a7c1ac835d049e0d7c170803503da10f221cc34b017e3a041c48e8f069a032c05e80c903e205fc03186930d1617fc91391bb166647dc8cf871523060fc4749438983e202dc1c48095030600c48f68389016e0d2c0f880bf02fe0c748d4919f246610e431c82571c9d10e604a80b70306043c8c9818503e245f48b8834d017a39643418e6d007a0584950442990221d221c4c34b069a02f406481f1017e02dc0318e811d0e1d6c04b9179053e093c128835906ba078c8d7434d83e20e2421c834c871310a40f8434d869a026405b846d030600cc21e80e9071111b61a581f1017e018c349868b1d023a3c74382850bfe122c2f7917b1156461a214c429232a33421a6c1f1069a10e6156919503e10d360f886970d160d34214917119a24a34957836f061510a607a81f1017e48e21a6c1f1069a0a042149171245910a60f880b705020d6405f8e81050a499c743434d869a02fc334817e869b0d340f88389053e10a404780911d8d10a605f817f069607c41a68389053e0c7403180cd0e6e20b438f86830c721c1c75b4389a2e248b40f8434d869602fc7438e911d02121c05f8e91012207c48c3875a869707c405f80b70d2e1a2c14d835906ba0dbc937830a83e302fc05b8063085207c47458ecf24ea02548b8818319a200c4019810f02320d2c775843d08763ba40748479091e124c21f846d049e2cec777808f036218cc066434b817e07c40bf834b1d624a7469d434b812202fc0f892751d16025405b8183023239740b09193030a10a4668924b245e1c84417872d069606c4777876d2352392422280a0869710a40f88ecf017e49d47458095016e060c08c8e5d02c23344917871f105a1d3439b82850122043c03180cd029a11e424284f10b1e3bba0f8c429017e02dc03181f101320d34037929d0eea0d2c05e80cb0412124c2c7858b1c8e10e467784f106fe10fc8b88e871d1e0fd42cf83d91d261edc86c85e88697026405f80b706963a3c0c18033087a124c74f434b813202dc031856f0696060c6688033021e046421e843b08f2123c249843f071218cc066808f01161dea319c0630e6e1cec416881f0f9a1d442f48e790c663bfa2f4c3f11c950d2e05f80b700c63a1c73391d101ea122c066873b103e1eec1a58e4706fe0e3474683eb07b213c427c858f1d2915be05f80b700c645c474391d101ea122c066873b103e1eec1a58e4700660dfc1c68e8d07d64b721a6c1f1017e02dc031834d017a032c10484930b1e391c67784f106fe0e348b88e8d1d1e0fd402085e900f10d3621482e303e2026405f80b7069a3b4c7478eb501ea45c40c1811919e50d3621481f1013202dc2b78183006610f4335848f09260d322b7c2e3017e018c7438e81244e122c07a834b1c8e0e3474683eb1de21c5400782228697124c39f41f183e23bd41a581f1017e05fc94e86391d890d2e0f88429017e02dc37586e912ba02548b8818302320d2c0d782091cde39dc86a91a91cf211cc71d8677088a4a2450f434b885207c4620895d012a02dc0c1811919a245c46998c41085207c44ae91710d2e1a2c1878753090e496c0488095016e060c08c810f19a245c403180cd0e6e1cec416881f0e3e1d441a5856f236a39ac72b816100e915be0488063019a1cec40f87710e6e20b43c2872b04a202fc0bf82ab22de196c65c82e9044a109400381e505ce028c734826d1c750d2e0318e6f1cb61e7c75541f1885202fc0bf81f1253a1d6c8b88cd111f61d6c04a80b7030604648b8829523b2018c1a5856f1d8e39dc730808f007a05840668737105a1c7c1fa80768adf02dc8b8868b0d2a1c3c14a80630122033439b882d0e3e02fc0bf9171012a02dc0c18119092218e4338434b8eb6025405b81830232043c8b891d9017e05fc031834b0122033439d881f0ea21f1431c80631cb21c4c765434b80c63b1c73b8e611dfa023c0b084f908650c7676a86391d7907c621480bf18820d2c8b881f1041233bc33588fe83e310a4620834b012a02dc0c18119021e00c4345917119a21a5418e870f188210a41a5809522e2334405b81830062043c08c831d23b2018c4a380cd0e76207c3a88c59085231041a59171128e025405b8183021e33448ec856f03e2496c12887a2928f1a5434585090d2617fc0488e771dfa48ac27c89468f471a2c34985ff00c645bc8b685ef24260cf48bb41f19daa4ac473781f10122491a2b7c34b012a45c466880b7030600c40878119063a476403187a325b2023c0f492fe863b03a4127831c8697) (ReplayFast.packedGroup 6 0x56a0acc06d02b1020e035808282fb02540be4181812a060239bc097250508260d582088e5b041c8744713816e38ca387c0b71c611c2605b8e2c8e0f02dc71546f7816e389237ac0b71c451a0e05b8e208ce302dc70f466b816e386a334c0b71c3118d605b8e168c6702dc70e4631816e38a22f6c0b71c69032603680c88bd306dc2cdc06d231d15be40c87828a7f03d4917444388ce435a21ec7012175109e03681b702ad108e32b827887131afc36a41ed80da06dc0f643618356019c1739292863b167c87e42e3821612ea0c1c6ef06f9033605f807f05360dbc1ac80d305790206416875880ff01fc0408095016e06d40c18025003e45747178e29012206d48c98193030a46a48b880b71c4a386c9278e171c320a1c03281af00860b8c04f872d105e1ce421180cd1c62121486a8e3285c702dc128825724b6388a03fc081012a06d40c180312506020404a81b50306007c012816900fe05fa05fc0b71c4d01fe084807f016e38bc31c8e228103020405f8e911d1e01a424182e31d0e3a2c74480b71c3a040c94e8e85051a4744037816f00fe39fc00f8039009a014c12983871c7a3a3473380f1088e06bc18f40bf86c2020405f8ecf016e38a4081929d1d823bac03786eb0dd205bc03f8e9d04f2013c026920f00a6094c72e8e49063a3b9a05fc0b71c52040c94e806f0dd202fa1b0c36102060204037869702de01fc02782dc870f01bc0db82fb02ad0d861718081253a02dc7128e2f087a43541b0431d88ea061c2238a8485c7020494e806f0dd2042418e80bf85c602fc191c10905320ae218ec10905320ab415e42e380de01448ae42ad816e0ddc71341ef83e6087205fd17f04f9020604092d7016e0c8c70e4081817e02340408eeb1d623b3c92f81ef0eda03e433b82ad1d621a4c34585ff1dd20e1c2f7817319fd0ab605b8e2902de3a74142806722da094c1918ec083df3bbc29e80b71c5205bc1918ecf1d3a1ba4760827904a62cb20f5c06b00a2020a040c08d017e02dc0d582e303d606ec86a80811c5e3adc76a8efb00ce120407c8677019a1cdc41687850f9a07bc081806b03ae077c9078591071107be7668ed4810302fc0f581bb21aa0c740f78427090e0b8c0d5808d016e110c1568e21244a3ae403581030cee075c0ef920f0b2202041f184a70fa61e843a084230682241a156c08d035602fc17181eb063a06ec0f78427055a019c24390d5239e033439d881f0f7602dc86a8e3100ce121c71683850bde0fb41ed44438646110a0f7c0bf03d60c740f790d503760d84156c10300d60ab21c4c08107c6129a18ed0d505c606ac046835f090e0c74213844300d603240b7810300d6025c3748388888702dc71091cf1c62019c06686770e6e20b43c282ae863b0b8c37490d5063a0d840b7827908863aa474b8eb90642094c33b8be8888743541b0816f00d6121c1af81ab011a03240338e9923ae39442b78ea486c302dc7118e31064218e4935431d8d261a2c18e929f1a0217fc22141eb83d64772191c10300d6025c0b7853f00fd07ae05f81eb06c2025c374832301c2035421e816f071309fc1c4824c8adf097c078916e884f025c05b8e25020605bc213853f80420134942824c884f02dc8788e2483d707ac1b0c363087907ae05f836103d64ad21b0c0b71c4a3af429f83608647025c374919d049507be171831d1d563af494f91eb120233c4660834303de20bc3b792571da507ae19080bf05c606ac04686e904f607ac191825701e22f8c4608be70a7a109c75d80cd03d24aaa0f5c0b70b3607ac70b453f8642042c86a80b70dd21a547128ed900d614f447e816f04f23a6c5f1825b1c8a013405a871d010243448ac8e5b1da2137467044398e7a0332211c47b247d0d861b08363809a01ac92143618dd61ba413d847306c20c8419183631dae3bfc12b853d17c50c8e374827b1c8a394c29e832317c50d8e2228bdf19b2095c29e8ed886c31ba413d8ebd1c863b2c764853d088a301c191ce9902df014487940bf817e05bc1b18e8a84c30144895416f811a02fc8fe91d902de3bac7588ee924ca0e142f781b71ce6045413086391d82108c94c8e9d008a0064384882f0f7247cc8b04261864614f40dd8eee82df1a2c05f86930bfe1a5c1b080bf0376098405f80d301ca037c06c816f087a4ad41c4824e86c33adc9158361061e39dc17392cb19590d860e291dc84c306dc05fc261016e02fc70e426184c202dc71480bf817e025c14b8439049d098605f8097052e093c013929904c2092c128808d03560d84082838886c347648fe80b71c5e0d8421e853b821a11b624880ea8873041421c443d816e1be47194439804e0e26010807e86c302dc7108e311c3e385c1488045088a03cc18fd215014502fe349868b017e4b5c0d58eeb1d623b0431c85ff1dd20c8c2f7817319f90ab621c81d6817f0ab496b868b016e1a4c2ff80bf1c523bac7588ee900d6041421e40bf8d161a4c2ff82ad25ae1a5c05f830f06420c7c75b8e7724560b9c626431f855a4b5c34b868b017e0c3c18f434d8d161a54387434b95320d0c557431f8642313c34586930bfe0c7c31c92631d5e0ddc660431f85ce39d43e2836082df0c8434b868b061e1a54284816f0a7a0e22156d2d70d2e1a2c05f830f1d823b1c7548e6d05ce383c349868b1d8a17fc3b48c4d1932))))) (q (q (q (ReplayFast.packedGroup 6 0xfc472e83de885714f42154ef184ae027c93c928a9ddf06a408a81749ddb0a6c1ad4cffa52a027a668c0ef007633442cf84b9030a33fa41fc04b107d3bae04b829f01d51d1620084dd00ee1d140984ee9824a0d5a219c06508653b9e02f80369dcb16dc76ec6c50d3d3b6e2ee86530caa02e276cc28303ce094c1204ed78916178c1ed42af8cee0aba15fc0ff01690ade15f80d5056d3b5655a833719693b4e2d585c29da31bfc3794ecf8ac239ba766c56109cd3b2e1dc84ee9d931a2c3794ec789ce1a642eb4eb9865e3ae21eac10109790f2e1e5802307a93b1602c84591d870e341e64ec18daa1a342ec4ebf8d36177275ec48f05c53aee37e86f29ce3190473845498af2152275cc34106513ade10b82dc9d6b0f0c2764eb38d8e0c22758c3bd1d57132c2754ea9877a13ba752c7010b4d3a8e1a182ec9d431d343d1863a9d3f132c2744e9d858a0b6a74dc56d22a53a661e185dc9d2f0ef48984e958b6a00da749c5710a893a4614f83589d1b1d6c3e7444f893a19242274e8b8b6a16cc01b4e898ab239ca736c54f1cd93a1e3d383669cff07440e580ea9cfb081c73dc13f05b9098e15282629cf318f43794e7783ea092273ac091011639d2738c091011e39c2402c825100939d624e844e9ce702340458337031d39c62d6863a9cdf1c04379432d85860d241964e6d898e151a735c29f24b939a603387bf24024604904800f04451e5604987949ccf01640594e658e66391c1c690ea99a3042c6684e63a4521ee2730c38507ee397e1ed8e5d891a01e2236c1bb021611b23f8c06509f21fc488c81509cb7010407a840300f1396602083eb07b6123403b4e5787ea100483a4e558bde3f42729c04d0165394608f8426837b06f408f817c9c9b195c23a4e498ce6178c3364e45824a05f2720c1051c7b014c86f4e3b835e0b9c0a54e35823206d4719c19302f938c610e82c705b11e1e12981e70f0d38be0db837303bd38b60dc81de9c57043415c4e298b761a7a713c093034938762b486f285770a6c15d42758e3a067402a82751c3938963e083d89c47023c14691969c3b251c86b8e1d03b5388686b81da9c3f20441e64e1b8342386c70ec37b0de5386e86b82bd057e03a405784bc9c33132c273483384ea20ca70bc29b02120dcc15a4e15858a0b5a709c10d0579384608483730579383e07f82bc9c1b167c0ef4e0780760ff42248deb80ee37a694a80a09a7707140ab4d33803e43c23bec77d1a7a0d82680c0e503ad33fe21f80a099e70a6c93e4cef851e4822674c1090975338686b84b899a3167c0ee4cb98ace1bca64cc321035605d262cc29b057914ee14d81c70a75313e0a1811b05ad3126265915897d30e041ec4be390220f42112c2e104491e163c2812e97bf044c0974b3b8892028250fc56709d1279608390f093470f4432991008033053488b80188fff03f43ff495d81aa034c1ac49478202068c23280b2920f48f43a84901806a0f3a47fd10d043923f60a68785a38a1d0a30cc2230ede1ddc3ad87c10f0a0ea41ee850f0c3123ee27c815091831eec973483f89ba04c241dc72300f120e64168156906f0144878483587020f6a221c0b308860772419c467016920c63d686e4905f06e40eb478785061e1c120482d82420b62413c5d307a1207e391807c9037040423180b49033042c0ec48138dca1eb41b3481187220e3c34f480d809e43c2403c10b0971200618681588fff12fc22184ba861b1b1c1834305860a1a4418647fda3fe0f6a18fc08b063d0ba603382e88ff7019c8bb416b890605aa38ac0690e291fde04792908a8303dc2a04431812210c23f8c48523e51fb604592968fd7180489247e78ad244a23efc47d25f51f7604593048fb70a2c90f47d7880e447203cc06300f101d6031807480f7018c03d407780c601da2e2c6a30b8905d604681748443019c11040a38116028a120c08f048105de046817682f302340bc43dd80d20f721edc06907b5027e045809e885b024421643d980d20f621f0c06907c10f7e03483de844f019c113422380ce088a112c067044905460328150829b01940a6414f80ca053a0a5c065029510ae048842a8143022c05044df8d4a137a122c08f04891b3635086cc8487023c12145c78d46171a2e0c6a30b81170e35185c28fa701b48f24791904e1e423e5c8270fed1d4e41a87528f0320d43c04763906a1d8a386c81f0e191f1640f87fa8f87207c3ed4747903e1d1a3ddc82d257d1c1641687048f6f20b440647af905a1f0a3d6c7af0f591e763d7879c8f6b1fc43f347b38fe21f5a3b3c7f10ecd1e8e40c88068f4320643e54689907e1a223cfc83f10011e163d087fe8f071e843ef477b8f421f4a3bac7a10f691dc63f688128edb1fb43fe476b90221faa3b4c8110fb91d6e41787b28eb320bc3b546e590761b923a9c8330dc91d4641886e48e9b20e43724711906e1b92344c81b0d11006638880188e1b1c3400c47058e0a00623a4c11500ca46aa3a0c06f13451cfe35f86d88e7b025c899473b812e44b239cc10b21c902e604980b8816b024c05a423180de08c221bc099086d10ee04c843a846b01bc11a423380de08ca11bc06f046d093e04b824e8493025c124424b812e092a126c0970499055e036815682bb01b40ae415f80da057a042c06b010902ce04980b28163024c058415b80da) (ReplayFast.packedGroup 6 0x472634c868d0a094706012801b2192050a8ddc62f0c5a16c42ee5187852212922fec6c3230d17e62fe868d0bf146de2b38e9ea36b0fd484748278052006c4134eb58996159c75a458d89e216328d7c657015e11da8d4c34122a5465e00b80071cbd46460208077074f0e9c3ad8720a31f0ff4807507f8e3e46641ec4e639cc6028279ac6c1062a097272cc6550de524861c08e5892371afc8c348a580de01ac1f684071e69217e83f88a490a3214442f89430a5a246a42fc5170a362482428c85f10a2144c42c518780da460e2658504a27f17bc45448a5a27e211c28b88a4a2d3059442350799c2641e28a0c06d00d63c8c27b8f66a27f01b4283889ea0ff038c06f858aa0c7089c8c68150a0771eb4421502d88be1bca7fdc0e101a20af27f4c655042e3afc16b4fc58b6217ea79dc0e301a212fa793d0f1004208c277fc7250f7a0fc41ec800900ed3bc614282e88e2b1c541114ec3a2820d9a73cc6990d3a08124d1c38107ce0f624b3c293044520ee250883b0fa1241e02689068eff039c06b81de8ebf11643aec38d086d1cc614480f1241105d60fe8230800b0c8412b873102ea001400989668e631d7c3ae877f0e621fdc003809e92eb094412b82491e7505e629e817892cf0a0c7784955835204540a8494181fa0654058493d89a224ee1ca869e92630a2c113491f835e0542483c0fb010523be41187f50b811f863f0818e91bf132c46dc6c70d3d236626683ce91ab16b42e0445186721142442c5b111091d362ec85d700be3b0a228c651013a1d343d0845091a31b1c27f48cd859204e416e48c98cae02bc13d48c787620f0401b48bf86863bfa449c05901712236799904907d6412a40ad0430c7241323e5c7cb102921ae45a865d11610d7635e825d8dfe1b5a101c89310d22234101870104ba0d7436c88df0d7a199c46d435d90d2074c06d80d9012e21ac440823d06ba0d24831486b90d21c0439f80dd01b2025443581710b1e40b445f823d0af2252a45fc097012a406a453c099012600bc00e89a308dd21ae434834910d608f44ad486b81b6036404b835d20c5097612e89750cba25ca101c25d10d621a444682c30406229c4af88e50126025445f9197110d22fe4968093012a02740b88f9e914f259c4b9895f0a9a2394322823d0ace257c1988093012a241c0b89191110d080e12e886b11ca259c44682031279221630f85d6840725cc2aa86a5040521be2ec869b05ad21ae37f886901b60364067835d05720df242ec34920fd215e06e80cf097d213e0168230908b1a7416c425d90d2213c422885704ba21bc4778171012e025480d823d11e509768b4918f10d2213c422885710d6221442e825d1d9e255212ec6a101b6024c04b802d012a154c0b882c30662406c7cf8ffb04ba1b943ce832705ce08c480c485d909e21148b4886910ae221416183310d42024c04a863d10ba154c0b886e5120e3e7c7fd879d04ae0c9c81382e70646406242ec869109e21144358857110a217404988a70a62147448f89410996460c8ac91871f89229e06d80d906b921ae427884510d2215c442886b114e197449d42038586080a453c23d0c8a0b0c19880930056007404b855d120e3ecc0c381431fd121ae49a852910c5080e1a4820290af46740e9913f126121164358857233a14bc42248898ad611ca42bc5910a42215a442c8850cba2202435c1850b2240ea427d18f117e213c466888910d6148446c8701118e233446491a90aba0ccc45348c791b2157419985631cf2229e8d7817111a922260e9852111b1213e45f886922d2213c2b485612075213e46a809901260254427888910d605c47cf90291ff6052446884cb20763b342988165118e3c9c8ac840f119211148154889812602548c84869862e22ec43488a7111146be35091ab8dca1e748e351a98c86237a453c377114d45f604980970caa45f2453c093012e09ec13b863d0caa22d410388b1114e22342d6860f0d5e430a8d3c6f104f521a64348892a33b024c04a91978ad2464609f81a4a3171b0c28248a38ac23a7a434d169062e22ec1b88869114608f445848a381b600b41188097012a3fe480b901d05ce2232434d18b10d205c44514fbf84b6094c7df503b81b2033c0ec496390c614bc4b14fab9f56095c81d518f81b6036404c835d00fd462e0e9918f0ad2462a8c7c093012a069409f918b90ae148489fc52910c1215e42b852f12613a0e35d913e920f025c04a832b1d06241a8c3c09d124d460e1a488eea2ff09ec06d80cf057939862418e60a2fb085c13e42038662080a4b8c69b05b9238e47189710c96237a471c63f0c8a238a8bdc1e90e0945de0b88907064d45ce25f84728fbb00ec03b92950fb945a601580d902ad458606d80cf0571457614e81fb0465450e14c912ca267016405a439f97322e1c1cf8b768407191411e8751247a0c92100c20104061a7a898c08f05063822896c1f30465121e24383850bde0f82894c5ef07bd449604884850f75447608481b901d543f62b184570de543a61bb82b6a1cb04240dd80eaa1bf0a5c15c4eed83723bb286dc0331dca42d40a150d98c26183c6b850d18c8e3b4a863c6090c1a18146b650c18c1e171c83ad0c10d993bfe19a83669dfb01b42834efb8aca450a77cc05f17c53bde20390769deb05947b74ef3821603f47c24e5d88fa)) (q (ReplayFast.packedGroup 6 0x37e26a869e8037006c49f81468037006c014cf1701c6037c036858b0a0d006e01383e707da01ac0f08f5d121a051c0b184f702560f8c105886710b201bc0358f370052006c45183d10c3a44fa105c027028e058c27b812b0a4a2164451885483c3051c0b1802709ee01b442c85070b3e217a0cdc453097501860d884f90299009e0cd814700da009c804816107c624dc79d859f1dfa3bdc846402783360f8c43a859d004e101c4659076804f0f8c2ce8147033600f403587090052006c4a181610222009c0308975114a0a1429f871f0e4246948c28759104e3fd40f282230bc207841e885bd041907860f083c30c5107860688029003602cc1e6818503c10186035870907c6038c06885a11fe621dc6704027928604440b080f507c6038c06f80d100de01840138ff3041610d4205905b214a0a1429f871f0e4247149148e3b21360dc46688f0b2155082e2058fd4804f250c088816101ea00f41f188cb114a14fc38f8721238a48a48c28759104e3fd401384071fa5009e0f280290036009c12f843f041616f41e748cb8bfa24ba013c02701462534128825711961cec81b4f0b83624492413c82709ae04ca4a1c0f5007a01ac38483e300da006c013840702ce102c8088075202a1c8491489751f2e3c6421f80a304a2097c4a1900092eb038c3ff48cb80da400481f81111c7516760cd88cf0336051c2ce88cb127f0584423490f854a0cd41b648cb80da463c808459d90ea04ac1f180e301a2395c8e985a30b3e13bc77e893f0976195c4ba890f0b3a1434465459d8a1a16724bac31712e924fe1f1892f81c6034425f806b0e12435a47ec8fd07fa100c85448fda13a1024850487787c63fcc2fe88ce90eb038486e45a19fe6118c46741e189ae04c20cdc06b028e3d2c807806b07c6037c06880290036066c26b84dd0a4a3d6c1e6887503c2158c0ec41e1a38201ac38486f306f207842d086fd1dfa254243ac3e30336135c014801b00d613747ad83cd238201b478f81630ad601ac38486f306f221d42b68efd10b121d606f80d100d63d9c2d081de833701ac0368f1f02c604ac06f802511fa3c2c43a8f2902fa066c42a8e9f10b121d6035806d1e3e058c09588fd1e16044438480e301a2006c0d4814d0e9e468482080b30162195c43a887720ae24bc49f84ef02e21d7c7b181790de63d9c2d090faa0af195c03685070de60de42d081e090ef01ac23284691eca0fe47ad487590ee46dc43a504180d601b478f81630256215442c85691d3d23f6035806d1e3e04448208f29035223f4809504181be00941ab500f80d601b478f84f109ea403c7b350138086061c098500f81c6037c2c74f4f8052006c2b08f4e9fe31a642764f5f8ba218ba798c6c30bf53c561f791d09e271b0c284497581c60344820494d84be028a4a1c5d30439214611e90ac869b0d347a5840121050d361fa83e71e91051e42883e30052006c0a385630aca15841e680250036050c035834d1e2a10047f8434d87ea0f9c7894147869a051a428c14712ea25347988943121a15b477e83e309e6214477e8f5e928701ac3f5856d1dfa01b47b28f1f1ed2165427a89431ebf169c36989511e8714c442c4f318ada3bf403683f5080e3d0c80849759e620fd479891d3016e0f8c0368f5f080225d48074f5f828e15b477e8f429e633cc40a34f4587e60ffc7ad4f318ada3bf4036806b1e623c7c7a1c4f5113d3cc62b68efd09e6227a78bc3e310a13bde27a885892eb17f486b494d9e8a24de1fa84072115243603583f50fd60fb47b648cf8802102c850434d87c615b477e8850828f051c1fa834c909b07a4174434d828e01b41a6840722d24042389c28b242d17f607180d123ad0d360a3885f1e2e167c1a6459d921a0a9449b434d869a02dc1f180e301a21004203909f214e476c8ec434d81c21c041a683f50bfa167483c45fd9ff63bda1a6c3f500de0d3482c859d11490d36142834d01ea102c0b285fd035e12922fec6fd1e1e22da1a6c06d2026101c2ce9010828f217c78b83e300d61c4c1a6894d0fd63d144ba88a51eca3da41fc8f5b0b4201ac16a8f311ebe01b478f8f6501c20184014801b20ae1bcc2e790dd079e17f47a0843f21fa11ac32b80f9050a3d8c785847b008a097c18f884d028e233a4bacf4500d61fac389834d07c601b41f683e71e423db47ae84f70b4225d2787d1550e1525d67af806b01c200a400d802720ae1bcc2e790dd079e17f47a1846b0cae233c4ba8f0ea0af00a400d90569ebf00a400d84e51e9f158c1e64f4580d63d2c1f68f4c929b3c5c42f859f0e25246e7b483e71ec10d3607180df00da0d32487c94d121e0a9446745fd8bfa246c312471387c6038c07080d100d63d3c7b38efd22820fb41f38f6b1ebe0b548ed87130dda1c04709890f097625347a28463054a09fc46751db8052006c22f84e507991c4e0358f6707ce3d7c1f68f6b0e260f8c07180d123b31bcc8ebc461097545ae8b586f4a38300a400d83d10ca60f3282bc3d1079a194c8e050418976194c31748a580de229482b4ff5880e41027f9c407081642a278bcf1700d63c547fa84071fe53fd678b8ff50b3e474a78bc3f51e2d3c6607180d109753c5e0358f1910be01ac2cf83ed1e2d47563de9201222e4824006814ca3a70f8c79d51d187d23d728e7c5ad0c82170a8e6c5b10bb1) (q (ReplayFast.packedGroup 6 0x3b2a863c4a9218d478640883ce9817302c8f047b38f66171a933d2671a8e145c5004d55a4d235542888a06a53f14b46a8529789a24332949c12302b54a4608581df01ce12f2944c52913394a162908b9c9443148c510528389261cca93cc4d10d3d49d624787329837306c290852b16ed306e60d8b96a4e346143dc526f86261fba935d1370a8549a628685271469499e289852d1445499609d821b05b9498e37f83170db9497e926925d80b2069292bc3c10bb5495659782a516d5494e2498436a35f16c48d752518b62176a927c2a506d949360d280fd0169492e010803507993b762d88edc9813492c32186451811492e6c98651185949169229240983714942948a0695d32ba431f86451835491629185271acd490e2f48500a4832944507851f146145ce0498099019e03748b9523f827e48e62b484eea46b270c28b8c28a45f291c28b8dcaa45b14bc28a852b140548ae915851d0a623552915ca070a3228d2713c0951c4d447688e8474a44f1ab43578c8c981b303432186450c7e303a912c6ed0da9488630e86daa43f18fc3228c2ea42f130c273508d8ca64232909c5550a9a36c2606cc0d1b46194461f52118ab2155c5775079871a10ea606c6490c9630326fdc4cb20f130d66fd864b0c8e30d26fdcdfb0c9e30fa907c05501612c262ac854d1611483636285b90d3d47fe34c868f23fd481e2a68a6ea3ff08b42ff51fb873213b28fcc4e723ef0e6483a51f580ba0f3a8f9c6c30d3d452e8a58366961f2c3c2ab855915d52b265648d150abe2b3a564c5570ab22b226c8c55f14e12c3e6c8855f161d47c602f805b09d9433e1a190cea0eb190483a88d4a3df193c3a940a78ad6029a8f6c54f0aaa378a8f5c05f07a13c9e0828f26a3d31db43df51e78b561aac9264e958bbe17641e38e94a3cb1b14185493b872624ea605c641181547868f0864f0c9a30328f0cc350ca2366a605c6450c86302a8efc05701652bf657e855f1b0547761a18366a3b70a8c13c51d98c8619046c851d7820202ca8e9c6430c822baa8e8c48f086d470632685fca35f1b0c2fa5197a21e170a8c7c519141145a61bb90f1017d3c2e7858506a2ab123c25f51418d7a17fa89fc0d71c8d44a636185fea24b1acc2bc883ca23b391c2478476a21714ac2978a0886b7039c1ad50d9a2720caa868c0310066093c0748e46a143039407390a0a18f12c407550ab8d8613fa3d9c7b30ff14286127909f806a391a846c3bb1109420e08584bea0b7416c6df50798d7e13fa83bc6bd0be9416e3308dba9ae319743338d70a0b319743338dbca003148c80047eb89a61a7a3ebc7eb0fad415e07c88c0a0830acc13f503f81ca077a81bc4af0b4d40561dd85dca0270f1c10cc2190bb940463a988230e15403e2d686a92185402614b82bc9d431a8c75050018a3e142c5014ff58a2a288a7f9c1b503b93a8632085ad1d4120ee07b883a800b0a1c00244518abe1142711c1ab1c4504ce02581328e2f122438b45fd8c0a17f277fc0f71dfd3efe08180849f573efc7d5473181161cc2157c0f9055d397607b8e5c8fe306c43f84e49891639220b5c0f702d535a624b8d689c5f04247174fd58226404a4a6c04512993c9e14c8f269e2b0fdc78a48cf87ea233a453c563114d05e60d681789fa7122c8944f978c0a436259dc0f316753d8e14d911c8a9313242a44e938a9a3a4a73ac6491ce9381e0798e068fef0a343fb4431890610c23f6c03b0fd93d3e0e088a49e8707040be4f3b8ad646ba78fc1b702b13a3e30190d09d0b0d0c8a34833820220ca05bc0b722153a060468e8f011e3a1494e8e810d261a2c78f4f37830200cc8c980e71c8e06fc03f48ef838223ba794c6fd0e7d251e02a89469e4311741378f21016a0084011824901d210da791c5ef0e293c8606a80d7049200d421b4f1f8bde17fc4554f1d811a0244261854712a53c660f982309e2f1bc437684e70d1e1b62785c8d10bd13bf614c8236826713740994ef7822e007c01983d1236e0f3a778c1f304693b5634d85fa8e2b465c38a493183d224c2746ced5065e0ccc5654d9d865e0ccc566498f8a9e263a60ccc191b3a19243238d9a9b3b30646fd864d1b45306631f86430c823672574cc190c9636fa4c7c55d0ab62ba24c1c98312fe14944c74e538ac213a26fcca250aa6260a4bac61112e935ce308860b0c2a37e26b4c3f111f933fe36285b10be933865c2860916fd1fae67087ea8faf33843eb8f6c99c30fd47f94cd196fa25d630a8bc887430e8c1d08b7492cf180c308860f1ae525466b790c71ad1243601d890c928703ec729493f809e43b249ec1f5043924de0798481063d24be2dc80368e7b07ec39e490d81de33fc03a48ef824e0d5a465c1b701fa47d2452c4930b1521de162893c90cf045c179815690bf0a64119485587f2112402380f308fa0e0442a89a30f7248043ad87d1074a148c250485587f2112402380f30a22145c1d28e8d0941209e28885170a3a36e238bc08d00d213cc0d6871713451d660ec8e6f03ad17f635585ab11de1b32014c64d2185009e2f789668037009c00d83f500da01ac33583e307da0f9c7908f1d0bfa00a47a787591dfa3c8c2798f431d7625423acc06d00d619ac2cc45a18ba6167616282dc841b159c276420b832a02ca0f0c14d0e9e4614099414783ca3bc2071c36f06b5) (ReplayFast.packedGroup 6 0x7949d0c38107ce1ff29cfc3e7070207a424587fc97934e745e48bd50c062f3a9ced39d178e18245e1539d8c0a183c5e6484f909e03aa9cdc02f079d045608a814c82ef04540bb539987220f3a9cbc2010e754e5679b8632a72713dc2995391807601da9c5c01f27154e3e1618326a71b023c0468f9ca71700cc1e753898eea1cd29c3cadd0ae22b6a869c1c521a54e162d8861d0bb14e0e0fd829d04614e060f7937f858a0c4402d82d885d3004400b82e8a6fb192c322866ca6f70e349295379822e056a9bbc6fd07111b6e35f86daa55f16dc2fd51dd827e1fba618c33723b9305e60b89b90a4226ca614cc1d255e30c260bc52f0a52305a609cc13185115fe162857ea6eb159c23b537389a614129b8c3110fdd4dbe1998752a6db1a84199855f20214dae1888e14a6d3442427f536780be4c621eac45507a944e689c8542a6cb2dfc5c0865b17054d8e23684fea6c3195c15b4e4b81f2392a9afc19902f90b9603182e4a6bb06c427a9314a6b712244d1535988fa13dc4d15357812e0a74075535589060e141ec4deb8802111c6f55353823e3d0a3a2c03d0e890dd61ba86f291f706c447d535187020f9c26e83a4a69f03d403c534d8aae1d4a9a5c5ef20f54d2624581e50ff9428e1f590a2a68f0ef444253458402093a81bc563206d3bfe23e8efe855f0a241574d25815e3492809c6572025235632088d49d33194c74c494d81e2253273ac5571ce94ca632a9328a3ab045c78f50db806a436a221c1010885386e0808e1a88e301948ea446f88e21bc423743a980920fcc1c085bf09ba0ea23fec5ef0ffa009a9a1c3fd008201da8f7c6a323dd0ac615982b101d54d062a88710a25f01748978142a67f013c041533d80ba0f3299dc2070b8d3a1e74386cc86d30cd41528368a67309fc13e82b1049d41062b89146814b029482053378126026423a533582a61412999c15306154bfe92292fe82531a3c348812881f703ec05a53318b660edc2eb400581e20012997c7ad117d247628e8531123927161a089c4a65b071c1ac532b8d8a17ea662c3c919894ca62da82110bb140fe06a903ea64f06d41ab52798d8e49e296ac21b25a94c961628ee49afb14bc6be523585fe1a7a8bcd2351861417e37b91790c6940d61db84cd09d91fae36187ea9f573eac82f8fb504be40d2991c0cf01b2077a98cc09926314c861a1834117ad4c7e37b807f22d619c298ec10903bd48ce029911a8577257415d5179a2f248cc12b86f49677011c59d531b83ea093298cc38d006d4c5e21d85b3071a177298ac11102994c4e14f824ea2d745e48b553118c720902987ce4700fd4c361c9843683870c2c18381c302b14c2e46d9297a5fe4a5a3e7c4a7025e46143e752d181a64b42984c2a1046505ee0bd81b702514c1e197834106cd4c16162880091b70b1446d480190020c1296ad0cd253e4b52630c6c5248a1a7a628cc5118c14b5609a82d8a4830d04621522d807a01da59ed24125aa2cf2915d22d24554c0e185930182461a7a7a5c3ef08123d2a97fc6c70fd54bf62ec869b0b6616d416e92fb826a00da94fc2c7059200da662c3b71989491616592449037016440d5245859a00da25cc491097149061a18349169d331609f92f498c333141a48c609b734914920929f1b714bde1a0832f0df64a0419452f5919a0b74163803698bf317c3338c5c9a9b04fc16f49fd9a9a27f2979c569216a00dc09b84e8a5e30b7c16e82c506314bb610b827e911302bc444526791a21b1c34e8306988f0d04623510fa21e29042bc8a34a003400493341a183421bca969ccb506923152628c3430682314275dc5651d75449608d811d0d3d393635492d29a4b15ac7264ce199c22e0a68dc1210a09341e2a8912493e7346c68385270a1a27ca68dcd1b1a0a146c4f849fd93fa34926a6cd4d0a1e353429489f2944b289428785291465341e4f785111a0d4bae35490749b4b1aa4351907509b640426accd590a1e14a451d4d4d9a3614744f84a25944a14746d24a0b941635326f0d2ed25d6149c2888d5c9a63370452f85111bc127f6698851113f92fee37e9150935f2fec2928529135d2fee5fd853113654bbe29285311445304e609850f0a5226d2609cc130a3a26ca6accdad0a3a28b2505cd59147614345054d598a4e14446ac4d4d9b5a28b428d8d4ca5db36bc518851b1aa14bae507850d147d30a660e8c290a22270a974c5051a7613fa973c565077212bc8ac84ef099a4b9c376819d08ed4b9e2b285a7033a4424237463b847618ea971c25f121918ee210863aa5c3181c70152df8c26183c5c152dd840e4b5a96dc3990bf94b6638086590de549ae9358750a5af0c6416b52d38d661ad464b51578d7a1bf48ab52d181ae163a967c4b3095603aa966c56909d14b2e361869f125f16dc49752c9a41a00da90bc399242d4b1e1d984eca587017c1e792c1806a087295fc55517294af628a852f13354aee28a852f14654ad602f88fea56314bc4cc52af8a46270a3d7c7af0e5545b607c8677051245b2927c5290a1e28d23b5c31905b115fe189924e887310e43b5857ea5570c4c954c62121ed35566aa8b96a54b18841c452698dfe0c5c39f524f827e0b62418c335106222fa61bc7530f4a493a61acc350c7e19143208c36a21f15c42b98a328f97443c46a467b8f9619ea765c56b027e)))) (q (q (ReplayFast.packedGroup 6 0x1ac4078f8522be3dfc1c08f7b02de43cc9e88021003e0e1c7b784f7094608bc119829907d23de2117c22f24a211b42838ba4894743cc01081f11f12203c7c2915f02de4f440f293831e4e08d492884a28bcf1be47be41e59eea040c0f28f7904c243c47b98053274507967c081f11f12203c7c2915f1efe0e041f985e7050a040c878816f00723dcc9e881e50c314fce8a982bc83e307c47c043e98cea0fa2891c16f1ee5089e07480e50df2163c7c34013835e019417390632412491c91b8013044d418e006800f20c51e7e33b80f905020a8414f8f751eee1e7c7b9871322461dc24aac28105320a6c7ba8f7d03d20b9c113918d12a9415e33b9056a7e309dc1298b24a77f3dbc1818f7ca6030484980415f89e213e40af5131836206b4898428d811e0a349044ee790223b9a9bec1af23d33dec17d8f6ea2eb07140ac51319ede39447b84ff79ef203e4144867722ba0aac1298f76802300442534e4982063bcc7808cf387da00fc71b415f82be3dba251cf771ee63de413b8253166107c67248f6f03e2128c7bc41f19c823dfc24581f113461efc8c082611ee633cc14c917499e73dd414985ef03ca089c7bd82e706ee33cc7be44a3820643c40818e3d1efe07c42458023010a0f8c20989a31f0a480433b80f90fa2128c253843f1fee16549f84e49820639247c28413010939260818e3d036e39247bc826121e63dcc00e913101d245d693e915386ee3dea898ce0b2745392624581f1020638f47bf838107da0f6490087d1092e06dc33b80f91c96129c7fb85910b2a22947c341f189e213dc7b781b703e138de07b8078901f180408184970f6e105404247b780a643ca3b8c2530555185e3cf8f7503e603e43db87cd101e48043b8848b00d20fc425380110bc245748968f77054244c47be81af1ede08d42bac2fb1ef500461f8848b0fbe4be41ef80111f0615d42bb8f8687d3178c7bf93d107d23b5c8f486169183124c9df484da70620f617a8f7a8f8b023c426479f8eda05bc780478d8bde122c900923707b6005c013476d81f20a4c30dc3f11e4512967b78ef5094915de0d3867701f211f42bb83db24021f4472584a7087e16449298f4f00663dc40d581a91efa3dbc18181568aef0dfc8844573a2ea3dea008c3851f060e047bf8011051219dc07c847d00d24814460877b087e15cc9bd8f868ae703e433b8595094d0abe2b982af0ae6178c1f782890cee03e423e80691c6e0aac19a878d07b61efc900876d0ee21f4430b861b1c924df472584a70aae47bc3a888410f3e39c490483450aee454a3c6c677051203e42b982ab066a178c1f7847d00d200443c683df0f7e48043b687710fa2482430d937d1c96129c1a285770aae488a3c6c0110cee0a2407c857305560cd42f183ef08fa01a471b878d0fa2203c9048e4b094e4df42ab85750d660d1441e478d87023dfc00b80090cee0a2407c8573055609442f183ef0e4648dc3e280790446185c7808f750b7a014c0f78f7304a61cf47bb45738bc60fbc33b80f908fa1e243c692010ef63b5c1ef8e4b094e0dfc1c28573087e3e0c9f8d2531f0d45d6213811f1ee206ac8ba8f7ca7df043c21353ed8df23e1a9f5c5ef0702122c1f04db98c3e19548dd4c1b983636e27ffc2d70fde3e4602d814298bb0d045aa4c4d98ba0d0c1a08c4c97b34c845ec834917b93e3662d8349197530a6614825b04a63e42614cf8d04ae3ffa60bcc1718513fde9f58ff7088e3e129f5c44908823e0a9f4c05f07a51f7607787dca7cf03dc20384a7071601da238d15d228609f2219c43308e24f9600a83d8938b27144e34c4b86820d0c62553e38aaa156453653e1820e4cfa9efc4dd07ce2802920c34324812ac619b832f15614f7619a833715053d861f883e51ec14f6e010803507a147ce26591f2a7b3194c9ec4f9d8132024c04b8095013a3ee47ce842502e224129ecc56707864cda9ebc3bd1c314f562b08ea8a1ef0c4c87b4fe384b6095c7f153d38cae43227f5c6910d3617d279cc1611fd523f630083f711f93cbe36080db019e024c04b8313057a3ce436b4f2d81b2033c0eb4e2781b2033c0ef85651c4d3c2606d80d906b13c167968f2f1e0a094c7844f2f84ae096c7974ed58d223b529e8cf730b7e3dfa79cc6ed04f53cb67838f2d04be3ce274ac6531d294f3e34882d68baf194c2eb4ff18ace0f0c7f88e98a79b190c2af8752843319541e48218a79709f46f1c0ff01652c265848b130aa6378a0a7c111029d430632390c08a8746643ec431b8636150a246c48d26a94f268cc87b0a78f118c7334e6381e64d542228e62a78b06bc98a534381ee4d0a3e5c6410f953a1e3578e869b6b36d42978a2aa78714842948a4aa78314a451b535180964d428edc6c5061d42b6197833d215a0d9411d91da9a37346c97453bf8726391a9dec20f0cb124060108900a777015405c53b9858e0b5a9dbc655042e47329dac6550bb14ece08181d8a763159c1e184e6a5ff4bfc01b467b8cf6171a9d7c6e904f24c7a0bec56502f903ee02680faa75b4c3c1c6807ea757228c2b093a980ba139a9d3c6530bbd32fe2b484ec98bb32fc1a48c5c9e47122c79143a780820e0c22383a701de01e29d2c56709dd429608585a6a0bb1a942ae8752a0ab415482e85ef214941562f285e320a94e8624593a0a7473dfc7ba8f810916) (ReplayFast.packedGroup 6 0x203c03880251f020fdc07680271c1a077c7c3850709f2216425a8a02804f4f448a98f78804b3c049e88f790182001c4078299052e3dd47bb85e50e261ddc3e08f8107ee3f4c03d84f102b23bd2009c80f01da4fe47c2886b01d63e042478013070a3e0a009c3f71dad001e7c08007091211f47c390d51f09001e0a380271f0e00947bc817902463dbc0038f750252501c7c085ef002638447be40259f02001c7ba80271f0e051c012802b00d611b4780876d1f09051e0bc80071eea3e040918f6f280e051c2f780131efa0a6c14f8f791eee1e7c3898f850eee1f0424393eb27fd051e0748179000e3dd40138f871f02048c7b7810f017a4fe49e88f851ef214ec14b81511eee1d542f793fa800f3e040918f6f09ee01ac780823f0bc2048c7b78065028e0a647bc93d1280e0a747bb808f05423df40d792092402001c7b88127024a3e0471c822707be1b0c1fb8168847f009c7c38147053a3ddc047940705323de49e881231ede0a847be81af01d2043c018880f047e15d20a3c179028e3e040918f6f021e00c40358f0107e2502c2f083df0f7a445c11882e1123e3c9a0bccf8102464fd20b4c69f0be23e220a3c0271f0e0094015846d1f0904a6012802b101e03b49fc80eb09223e12013c031004e3dd409482a107d2009c7ba81290542048c7b781b11f0213e4a03810f028e491c047929d1eed051e01881688253009c7ba80311efa04a40a393d11ef20a640b4c1690bc208ca0a3cf7d1f02043c0918f6f025223ec69e80271eea06c427c8065280e491c1468f77053a051a094c0271eea0b84091856d000e3dc40938031046a08c47898226804f048c7b7812905ce009c7be412982523de47c085ef02f2048c7b781b109f2501c087816920c6491a013c1291ef23e042f78179101e0b8401341799f02048c7b7810f052e0a6c7bb8f7d05ce1e3447d41478062023ca074129a7a2048c7b781b11f0213e4a0385ef01c739a417483e0800f04a47ba81231ede06a47c094070bde122c00380e31ef24f443b782e70f8a3df2071c0071f0204a47ba85ef02463dbc14b8f7709ee2552003cf8102523dd42f781231ede203c0bc800727a205a47bc82e71efa009e0718f7a800f3e0424581291eea17bc0918f6f0352023403294071c1248148c087c10ede09147bc8147004e3c0400b800707c205248e1424582463dbc0948f750ede3dec1738f7d21d205e67c0848b02523dd42f781231ede06a4046940705c21fec0b4cf8102463dbc08780250056203c07693f901d63e14248848f1f0e1fc47c14129806204a40b493d110be3de20b4c129280200c41228d60825300c409482a1107a08c2094c12302d204a4018817927f24f447c28f790e820a6470982cd06ee0c220bcc5e11efa05e43b7cf8109161dba6b0cf810edf048c7b7808d0352043ca0384f7248d05e67c0848b02463dbc0d4808d00ca501c08780330062203c170876f1ef24f441189383254648140748f7723421f041908e471f060e140bc83e1047e3e1a3e2c29b053e3de47bb93d10f8914ee0918f6f004a00ac407853b021a3df470582e71ee908869a78007044134ce0358ef51e011e368c689308edf0a6401883e88aeb491c122c2e10469048e122876f0aea048c7bc82991eea0a5c9f64245823e3dc42ba81231ef20a6c7be82971eee0c8414c8f7503d203a4a0380332432091431c940882473e043c68f7527a234cc7808f7b023e3dc40908123280e00c417d940d046934ce2ba80d51a65051e9e885ef028e448a3c6d40127a24e8c6b08067023e3dc4046940724123e041fa878ca7db3ddc0f480271f0135862ba811f1ee2501c05e81ab1efa01ac1508f011eea3e043edc3f51e4515d67c0802b004a203c3ed80eb0aea3dd4a0380ed00d63bcc1f68f231e011f6e7c08d611f0a15d47ba87db280a3ddc0f48479023e3dc4a03801f004e17bc3bb87c50f8206b4a088f87070a124c7c14d618fb650147bb84790aea3dd408f8f71280e12447c08f870bde06b43e247dba7da3df42ba8f75023e3dc49fc8f850922123c7c08f871f0617bc29e806b1e0203d47bc83f50fb635842568e2ea82311e406b83db0fbe3c041f18082a813391c7c153ed804a00ac407940901da4fe40758f8509224fb2a07c24f1eed502608f8f71035615d47ba8067280e00cc018824f1eee07a41909409048a18e47c1910927d9502604694072432500495145758aea5022a06ce3909161784046880f02ba1b0c34f85f11f120fdc2b98258a81700c41195409806208c2a03d407050200c41189407052a3c9aa03cf7505163ddc14094058062093aa01c80f02b147fe16591ff241950062458f80a73f3df40d78f6f03563dc408f880f06ad38ae14b8e2aa46b0b340919234a1d3203c07147db9eea17847bd90dd21d20a5c1288f770fb64e7c31c93ff9efe4ff621a8f8280f71ddc8d287c10e3e0f6c004807aa6230e1c7bd520387ca480a238c28f26210c562f085ef1eea0a6477e82bd057211c432a8627062a3dea083c10701094fee8c08930a7f303dc9d153f787ca2fa29fac4f71edd38ae1338e2aa7a303d49d1c06b1e013c9e41e8f7c909b1d5c3e083de901f06e47be81bb27d9186627c83de89474e0c0478f7687d30b84118422f82123de20f8c2951efa0a3c4268f7683cb0fc471b406b9f0207940f88f8910d6)) (q (ReplayFast.packedGroup 6 0x222a00bc4a3000f3df400b8f75007201f47bf8007011e3ddc0fd80911f06004406893671ee6003417080131ede06bc076806b1e023bd4091407980f20042091c14b23124b1203ec011045e00e40488f83011e3ddc0088ef300fa4664091915c80fb01ac78083fd0022035c71c871f0f9a396c7c4915d1ef617c436282f10d3e392c21f930c8073004c7b781af002203b40358f0100c61eec38f80e100fa00e47bf41239f02178411f40e19de6004203ec0131ede06bc0358f0100c6004407687bb0e3e034406780071c723dec17882fd007e3dcc03cce491f0100fe0f98ee6802f004c7b78f7d035e0044076806b1e02461c6998013802204247c08f79007e3dd4142824509e2004c38f9199234a03842f78223002e0f72009c007101e055c0358f011ef200fc7ba824509e2004407680d1019e001c71c82e10d8e01f47c384fb07ea054403c8f730082004c8868ee71efd01f6142806b1e0200442448ef307da079411080091c4a1dda01fc007262100460088f80807301041fe8e368027001c407815705e63dea008c06b1e02004c0088f75050a4f443ed401180264f440358f0100c6001c71c806f0022036c140829d05423ddc7be808f00723e1424086771f020fc4157803f1f123dcc0f9861700fa17842f9866d0df218e47bd8f871f06009c2bb92031efd01f60358f0100264f440088281053a3ddc1508f7d00723e147c083f1007e3dcc240808f02523dea01cc011002600e4140829d1eee0a847be83e301d24f440358f01000e5004091871f00fa3dec1c38ef48247023c9e8806b1e02018c40787bb03663e1c2cf858a807f023c031803f04a6079c03c871f0e4e1de43c58ed92516051c154833f0cbe1eea01cc011053a3ddc00993d100d63c0401c8f890cea048c7b98787028e18e43c48f830e4610d472d8f7e8247004c01c8f890cea01ac780806f000e07cc09193671efe100c5c1412380d63c04008829d1eee3e0c31c8f8107ee2e0201ccf8102d24ff4008829d1eee18e40b4803901d2004c0358f0102d63dcc070812282d7174c778926f0c5505a60358f011efe0fac01c8011053a3ddc00982a302d23bc49f88f7282d301ac7808f7f07d60104008848b053a3ddc04782a11efa0a0400993d100d63c049be82e480730044245829d01d2036c037801327a201ac78085e10be608ac01c8f8302d63dfc020838107d6397a01ccf77054601ac780863917020fac7bf80391ee609dc1298b348073001c71c8f7b004f0b3c773401180de203c0088f85237a3e0c7c080111f0a01bc40780391f0e12449ab80eb004e3dda01cc06b1e020fd4241809100264f440358f010512089c12c82e50bc200fc8968f728023004c0088f89055e3e02008c0131f0205a42f082890cee00449e8806b1e02079401c8009008200fc3ef8f7f1ee61efc2e981f30f16087412882aa802319dc23e806b1e020fc49e8871f0e5246643bd801082d33e0400982a300d63c048968f73007e0794393878b1fed051e14187708027004c7bc40278c7222c2009d1530025009625d807b097e195c7374013844a004c7c48027028e3e040358f01004a3e0c0b58f7f07d63e040098f89028e009c0128f8302d63dfc1c0816882d710340cd40259f02122c012838501c20f6c3dc9219057a0adc14b82511eee07a4238416989161ff49a481e91ee638ac7bb40e180d60fd47804027828e3e04012880f1f0a03847c181691eee025c71f8e0b1eea05e40368f6f00d63c040b9816b0522009a0b9c1af004d05a67c0802500d63c047c280e11f064be43df918103e205cc7ba828b126205a40b582e10ae63dba0b9cf81004a01ac7808f8501c23e0c97c87b9085e051c4078e0b012a0a3c31c84311ee205ac0b9890483e303847c18f811f0a07c4112d2771ee907c6012806b1e024be43dc921903d20a2c0b5939f08e20a6c95940e181c23e120bcc80f1ff638fa070c147101e02647058f7501c23e020b4c47d00d63c049fc80631ef60dbc7be939f05ce0a3491b8930828f03a49f940e1852601ac78093f90c3501c69c1928f04f9009e1b98f7c804b004c7c483151f01004e00985e31f01004e00988a9002601bc03686011daa00943628875061500967bd8013004a0384874402580d63c040378f7500da009c7be8291028d004e30080130bf2004c435860100d63c04003880f1c1611e47c08feb02d23e14247849103e23e0c7c38071251e3dcc0128157004d01c60358f0101220fdc0bc825900e2009a0b4c06b1e020fdc43580071c724fe40128f73251e07cc3628ee71efe08fc02087c10e5238da009c86b00263dd40b491431ee608940128f80844b01ac78080072622009a0afc1fd046500960358f0107ee00fc23c8007101e398403c8f830e3e124c8cc8f8707be18648f4815e802721ac0358f01101e0a4c00980eb004a3e04245822480270a4c0358f0101d211e40098f81044b0fdc38a401380d63c04003880f004e004c3df9181044a055a174c05321e10a7e2098106848b001ca01423f88fa0f9441a4227a26205e60d881b3277d05a64078ede82a300fc0768078828f3dbc0d784a482530fd48df8ef11efa0bec7b78ef509ee06bc2194123807e0a249e88f2300f23dd438f806f0ef2203c1448ed91e463ddc9ab8f7480f712ec2b184be80e30c0c2f340279dea3dbc43593f91f0a) (q (ReplayFast.packedGroup 6 0x3fb4021900b022210a604f872f0e8e04bc0b782228737072402b80fd0161072672581c886c3446408a41c99c723fb47a6803d05be1fbc0c2900b044604441cd81c9025e40ac3a18429238a02043928c99209e0d8429f907d1dda41b264cd163270641f464c906487373fb401e8185022204bc21487250e8e1cbc3a1806305b21a4434e82df0fde06547e5808b01de2abc04f80a104a238ac71b906d210e4a64947839b20ca45ec82741c985b20b243f781851fda07240ab900b0222392481581951f96010c09784290e4a392c7a68d67155d392e0b782de9c930b7c724816f1e9939267f6811105be1fbc0c2803d025e1d0c21491c501021c94724907d06c23264827938320c939261b9906d0a7e458c8274e3985b20b243f784269c6f07dc02f821d2116174c1fb90929c57044407880431dc604bc3a18747238a1cbc04f825720ca1cf49cb904f1c7641f26b3c3f52115283e278922b1ace145c5074d9f8d22357634e8504987348ac51f8d5d0a5a3742608cc111b3e194461c4c118c9e19346084e278c9e38963268b269c234ec434c8e989c1b1a8c323936e8f971a8c3e543278f2e15ec19386872171382e323879e9abf154c6af4e09803a4e6a3d3c3410f4d381678881651fb51e9e1b387a70e15380e0db8de09c0344e49c74a9b8686452a1a5ca9b069510e6046853d090a10e26fec18700092a6e1a083491535140686a85009beb132c7664de1a14a075a280c4cb0a01370615e82769afb14a46be4db59bea148c6e04daf94921904526431f81e20c7a690cd210cce348a6d3cda714ae190452e4da78c8e18fc52a42ef85de0d526d2c103107935ce34886970d3a4d12389d38f064a04548c687129ac304940c04d558692451a18ac60b0629351e18b8e269a670fbc7b04d0183763832002c1ab000930a623e93f697d709b48a44b7f8ace4b1a5bed19f20bd2abe077939095031b0c95743d5891e0f5253fc16326b9289e279935a938b1bf481b43dd833a0f724b8c08b2719259e26593aa820304049e34955805e436a4a8c2c5252d247e3208da490ef1b1c43b48fb859a4c0a458c48122d9222695d922e8edb1db46f0444f8aae113a43ac2cb2419219e07e8e66841703f4105485f80b6453208ac1a9022921660df8eea907b20f41fa83ed07ce3d7241ec83d08020fe47b2483da13a101c7ad4137827a04dc497465f8dfe197a41ad21d0b8d209e2b48e18901f18841ae47fd845a08123fdc2c110391fde1618e828fe3154c0b8926a8fbf1b0c26584fe8fb71a8480847c58672192c38847bf858645da3cfc3370e211e36742903b18611e260a48f928f0f429425d85a68efb1df470186671c091df632e86611c011dde40081568ee31a8c3528d4a8edf16e4127476d8eda1464977476d8eda14742948d468edb28042878a028eab40046aa45758aea30a47c747158a0a045c974415f86120c2c150815e8ceb0c4c70a466d8b9e18a232fc3170c370b5c34886d88c331a5427086f28c2f132c74f84e700ba0f3c0198391071a13fc28281c521de055c433807f11bd1846162930a8c0f0b0c40e4603808e0e949c480a08be70d0493045ef85aa0c2a2f3c5e715020cbc53f45e7866a0cc4557457786720cdc5f943a186720ccc5f54245892609121cec3a1073a2e2a2bac09b18523ff412f90048ae700840188142873f0354680439d873e0e841ce8b7c8a7704ec09a892e894b01745f143a187420e7a251c7b90e420f640608076890f044c3a2442b890a10aa0f2c1e508fa41fa238c05b00ae0692236c1e90efa1fda219c0cf01b20772218c2c5264a4b221f5ce8b042e05aa1f4c21725e90f9602a91d687bb03f41edc05501650e1e164815a83371bc40cd8ebf05b90dbe94f930f0d3d0cfe6238c5686470c8c301860b16f90c8e5bf861117850c563038bc6802300446b983150c2618346fb43159ae637f42de8d7325c10c0e018801f04390146028911a85e73a2c2ed42f1867a3a1a15ad29f05b90abe4b885da841b0f14106429d8b62187c92b429b8dde11da148d37f26d50a3610a813b05b9096616282d71d6608540a9803684a70b14188837d06460c1a122c38d1c8d08fe2ae8ada844b209c11285290a5e369a117d3c31b69005e00b8fc31f5a094c7de422b8dda0df2112c827044a3742113c4af21d5089641385231b5d088e8058fed02c23d32110c22114a228c42858a3e844308849278a26844314847fa41fb81ca08ca0f8c1b503b106be32b84ba807f01bc01f41a389964ec20cdc3b70792139497a4179859204d475b417387724e920b5c6550bb905a6346868f1d2d054617684f5228d052e11e82c306920cc4192414785ba0e6499d4129866a47ba091c21502820b72070c1010161034632b888880fb1a6c346830680f30b5c16f811b00aa068c0598567028501ce22c907880d704649af4039938a0d0c1a489dc802f005c830825b2079005e12f82572071004e14c928f26e20ad2008c9511f2e259c6bb4007800e004408482891ef1001ea00800700260dc47bd4013800e004406a880f06b1001e008822f002203b40358f0100c6004c7b78f7d035e005c90492370f761c7c0038f7505ce461c11080e100e607947c04007800e004c7b78f7d035e01ac7808063002203b400b87bb0e3e035478c80791ee5005e00380131ede3df400b8f7505ce) (ReplayFast.packedGroup 6 0x14746668ccb1bea0e6483a8cd28f7f08fc2b487710d5e04fc3df8b51066222cc91c8c991ee2081c1cc80af2182300a4e4c2071f011efe09f85691412147474f8d568ee308fc6218569027e272474f8c66847f354411f8c7319ae2b8c1a483330f7d08fe4ba8cc91aa208fc3b88cd518ca352c6b78d4f1a922b643238171235535be2948a0d069208fc3238751247a4e3c50281711305352e6a58529141133566678cd50c8e1f6a664cd5119920ccc56c852913053326664852913bd359632e8ade9887310c1998a9c98cb319429489c89aa33e640e98c1a847f08fc7cb8ad88f7f1dc46a88d6f1aee31cc66b8d6515c608fc32387be9f333e3c1aa89750c5e0c648404f978aba154c6a44f8fa482314c920834919653e2611e8f888f130804126409d813a1e227c4c425099205c486c85469f0f017c7634f858fc2151a7c1c51d1995319e639851d18cd3e061cc90c09eff132c7984f7d8d3a3b327bdcec709d13de62a9855f1a812b5e2a88ad69eef35dc1788c7098d32a742a98c689eeb2ac46678d6f1a1a0bc46364eb389da01b426784cd042a083c01b4ab195623acc6594f7381ae039c0eb4f718ad213a47b7c4cf1ed13db67b68f6f088a11047e34f6fa10a11247e44f6d9f96424422390869ed34c9c0d24c998ad213a427784cf099a4c9c64c4f63841e3b1a46cc569027e22cc91c8e5300be2362761cd6f141214746ab47f79aca281428e8d52867b0cf476187f6993332641e74f61845a3d7631785fa9c1f09e4707827c8ed704fc3b54e839d06335a79cc6990bfd1dae34e876a8ef315cc16e401b80361de23f1c01b0fc51dce00d877290bf006c42f4137803604da42cc01b10b10fa600d83e885e7006c17942b580360ad21f5c01b07d5096600d8258925f006c4974f3180364b2a29dc01b0a75066e00d819a86df006c1b74431803610c2793c01b23793b9e00d8ee6804f006c0134f2380364d9a630c01b18c13a2e00d8e8a909f006c42742b180360ac2789c01b26c53c4600d92fc9e0b006c98c495180362542780c01b25a9184600d86109deb006c9794ef380364a7a662c01b19893bb600d92ce9dd7006c97a4ee380364912770c01b218d3a5600d8e94918f006c4634e3f803638fa4aac01b12a93b7e00d90e49db3006c7754ed780363d8a3cac01b0f2939fe00d8e7e9da3006c86640eb803603aa25ac01b096900de00d80369d8f006c85a4ebfa7ba2b1c19c8bec9d670cbc1998ac69d0b195c768423f8a9e08fa741cccf0c1e3352734c657015e09f2730cc710c1e31ca72fc6af064130e61988320941f283c61c4e5b87661e4a725c01b02764bea724c1092011391608b81589c774c040ac4e3987020e926aec65308793346326934080db01b416e48b7827e39ec34e8cbe916704fc73d869d09d122b619987f0915322a416e47f98d52157c19041918ff202743b3819091531a74729489f9e0a05942ba489989821a3c72948479aba0c3a037c47d07b101b634e84ec803722b4454806d00de006c45688a9113214744234899916e188444c406d913e01b48e48cd080df22cc03785f8916722a4456c8b30cb622b271bc63f218938ae34e8e7a9b2302bc32b827e817b02f403b4d69827e211465f4d678d7a1b626b0c5610b4d34ce2a9936e99a301bc8944c9980ba497254bc33106662a5a5ebcbd71eda428c8544c8980be38c2541c33106662a0a5ebcd691a663da254ccbd706722a6263fc3bb0bad2dce31183bd0daa1bb43778ec695fb1b5434685da89ab158426a497592ea4b7c6688bc692eb2f544ba8b8495cb0f441e686532399276e04580911f4d2136426814c9243122c1ef47e38d8e14148e486950d3a1dca051c47b088a128493d80a28f17023c04580911f711e162b084ee8ef342d42764773a4f24bfa39dc4f509ee42621c9c521173d08961c993248443089411042278cae089a393cae515e6143c573463997aa2ce41528b728a7f06ec2d3446d89c6440a214c4691ccd0a2e2ab8d90848314c428c8a3c83d307a41458240873b3ce47a3439b8c461b6a190c6a10fc50aae30f8cfe855343fc798424389ea0452111c0d301ce12fa0e4c39d2111062657e855d0ab62bca0c0c09d1f3104be097818113b6143c4e741818a2214a464b412f939a31fc28e8c8881e3120482b40659fc6001a009c2d905921fbc21381c91fda402c0328111002603c483687ef05be0b641cd81f7059209441368d6120ca40ac047828303520d8c7a6822301ea04bc2368321209e01bc77885e103024a8c245908a83034864121863921224d9c845908709162482097c0f5007a0a0c770907d22c6413c0f4853f0e3e1c843938779230a1e2c9458241025e0aac15483330c7e062440940f180260724038d26d05bd004e16f8fed1f96010c80581110392004c12882d905920604815818700e241b4078842880e3072400982d90592060481587ef04a2402c139826700e21dcc832904f232a11b483e40139fda3f2c021900b0222072439d906d0212004c8278773232a41f471d874f230a359c097477384c2088a39dcfed1f96010c80581c9054632640fa873d1cee1cec82780d501ca41f41738e2b2056061c3c2877303b21c041be478582221e143a44e2b8392391416c4c999f963fb40e490651932359e0c3902b0302049416c47738ee6088a64cc25701e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c44b542bf84e20afa74bd0571f960ffe1ff83bd1f4e084c10d886b1d8e18041de84eb1d2e16cc6644fcb934a3f2c82b8601235e3f1a82bc9a513b2415c4d286cb1792334c2b0902b20bf14745d450578a5e2efa6a8c15b26f2133c7294c878a3a2c123f8c4c90af21fc24eccd51173d274e643852913b10a7610d829c931f274c290852f13991c9e4c787270abe154c6bd4af595ea2be42ad8aee95eb15742af8d7e8e4f263c57a8726a07b29cc2af8b8aa0770ccc29c4c9599a62d2a647cc8f0a3a2752641cc950a3a27625fcd00702ca3d1a5fac605146d2f963558bf893a7274c2948c82957f2d6c3028b5c934314a44d04a8f951e2fd45684a91957e2a441998be4957f0ce41988abea07304fc6b482d9206f0efc1d78ef2a0571b0c26587151d3d404626892e89a371a7468d500b85ae0b7c09d8ef2a013392c16e50059c963bcc16c5001a00215642af8c7685170a2c5c4855914d53e4616b82d906063e423bcc2c70ef1400654f8557154d3f4e9088b129f7b263c7de4d8b971a157c53b45558aaa4f8c5cb43ff87fe1832648cd8b14e92fe635686af19210ffe66986cb0c020ffc5fc93b702a13d9636184cb0e2a228a7a5c2131d8d36361e483b7006d2fe65fc900107fe334c3658151180321ac2b4813f206a22cc27484cf1da12fe6300900107fe334c36581511eca21041ff8c0117f2300c3508751247a0ffc5928b8102962d42600cb25067229a25fcc3ff2009293e5278bf90c863002527c6450ca2351230acb790a3a265a1ffc3ff0c024edc7a546138cae32e2228c45115e2154458544518abe154c6c643ff88a2293c8008cd30d9608fc1ff4451949e074c1ffc615080a0ffc30990010d4218047e98b8f166e114453c4fd3978e3d962d88fd2949f1854298852b149d3d6e1db82c719913d2e30a8613178d3c561f98f5491fb23f478a8f5b07f63d921fbcf4b1e9a0fdc8454c758abe154c63a4bf586722fd2800d00116ee400430a8b9ea003149429489969aeb29e419c8b36980740046ba8645180540166698b3ea00318fc3258c008aab15742aa8a709f130b0c7c44327977a2d7c53b832717653ff6199833114c13fee23083ca9fef045c8ba4ff5876a175a07fc27d04f203fc1ed4299a2ba0a627f6d12502853f8e01b8e8b24f137fe19a832f164130ee61d8dfe9fb7134c7bc4d65876e35927e9c3c30bad3eb676384e69f33035c0584c3b8c7e192c61d4cff94ba19144e04cd399a618047d68f9919fe18349ea83bd24fe106a7ccccff1f323f2e2948b929f8f2e7c2878ba897272e6c3048b9e9337266c4cccb930a3a26624cdc50f0a52266a7decb870abe29b27d6ccff0c1a334c7d683bd1f4e05bc7de4fc38caa4bb27d6ccff1f593ef667f860d19a618047d683bd08353eb61c98609045d0e4e1c98bbe9f4f21ac30085db055e36ae2d98daa9f33268430489a485730354733429984660a6413c410982120ae27cbd0b3166d37fe6ff864518793e0e06a80e90979183630686cb19c1183630a860d1799357e6af85da9acb16c41e48d6499ff334c3008cfe87d333241f44d8b8aa6157c6c54d6b9ad601fa7c0c52125113de636393349eef1b1c2658d6e9eeb3b442d986109b5716d46644da982b20c226cdd135224935266cc86671b35326664c93c11b512a3e19a8337151d28ae6a48dab0a3a28aa6a4c5290a1e28e22f3c5e71a920ccc19c8bdc9ec700d4011821c9d0747541824e6189963c2c74f4dcf858a0c449b59381060d355e6ab830a95eb154457a4d7782463d8a6b7c69f0dd613a26b6c337156d35ae0668b7c9acb3b1c6304d63866e4f326afc16f0831255601189549aaf0b1417b92ad02b1354e28c8531133533260a08cc8826f15a434c813709d1353e2b086990b6e33541e78ecc9a930cdc2f34cd5a75213a2669c6cb179235243638cd30c1e1b2c43586011a9e25d46a98cd5173d354e669860f1aa314a44d24d4f99a6183c6a5cbbf0a5e26926a4ccd30c1e34465d4851d1349342618891dc99af335c6e7851d149d335e29785151479334e3658bc90d9625d46348c730d8e21ac3008cd319ab158470c896723060ebc0a98037125e31c2669c99f199f14a45cc4ccb9ffe15cc0a987e2999304e401b4c998a3a143c5144c73974a14744cf4bc58cba2f12638c22d265531a65dc852f133d319e08b830a91f723ec0e14c6586a203aa621ca9d0abe318a571c33720b92b6e2688f30823304640a14ad79d8e396a420cf7915ae2b6a193c333069241042b88171064e2102570cf8313bd272626589c895b30e646fa49c9a486228a3b8c33923dd1dae19891ee847f04fc3b58e5282a32e144ba8ae315b22d443b8823f18ca0d24633815115c21c2c4118797271e05c46b141518c8e1abc621870102a2272229cc1710aa646aa0a8c56105861abc3858f0f0fb6208c410856d0f2e42dc3c785a7271e05442f485010a72354a4e4c56109de27244544c679ada19746b54c6595c62b645a887711eea31947bb8d1098cb3e3c323870b1e1e1f6c4118797271e14e41788d0898873c3c3ed85931abe4e1a571cad90ee231c46368e610c8e31a43ed4ad9847e04fc2b48ad909d248e464c8e9f1ee21a542358e6f141d2b6611f8a09827e15a43b584e88f7f1c0c86447718f7e1dc41998d6515c11dc611f87710d5e333c74189df0a5e) (ReplayFast.packedGroup 6 0x1abc4f889f70c8225f42ae8606903b27c429089f48ff71b2c3fd8ab7103925fe1cc88d513411fde36586410642154c3fb85191465207629289a10b5a19043fd86af07fe1b2c40e47fb8d961fec10b917d07d60edc1e48ef325ad1fee29284d90d5e0ffc5588ab509961fec4bf83371312397c320910b1b5d26262a591f9149125fe4c4852b12fd1fee35786cd10461a8462487fb13fa0cdc19093cd210927f662487fb131226042ab89fc956b3e043208985066e0c842ac8553148126164c4851513092ac64be89f513ee156432089fd8d5e181e4ee83208a4b181c558852909b21abc1ff86cd1046149417886af0d9a20ac3d689fc8a4b1b2c3508acb0a4a3a349e68d1307760c647f4460787fe181c17886af0d9a20ac3d68ab10a5213644fecc311569181e55885290d9627f43038d1e95632b243658ab1156f085c8be88a907d63d6c96b4ab18a6240e435783ff15621b3441587ad18622ada55ec6410b5a207640e90c305824b7255bc6af07fe2ac436688230fea0bc4564851d09b22af455b8df518920e648e988d521b52af635783ff15621b3441187f505e22b2426c8ac71bea0e6446a8abc958f13644f74ab18a62136435783ff0d421b344118ad1042e38448bb8d03158e2ac49e64ad18a6240e41ff86af09b214745648a570d9a208c3fa86a115a24f3457b8df518920e6446a8d1695ef2b2428e86af07fe34ac40e82c3196d2b461ff8a570d9a208c3fa8333196e37d41cc88d51979295e5668a5715a12b26297852909b22b2468e85290a5e2bdc19b83ff15bb0d0c7434ac98a5e14c428e84d90d5e0ffc3508ac905e21b34411917b042e38448bb8d431ac62b728bdc6af0d9a20ac3d6917b18622b728bdc6af22f633ac62491d91cbe152c58791f71c3145ee19b8aba959314bc298851d09b21abc1ff8d291592342a8bbc217077a0faa564cc49159234543218cbb064127fe509851913fd45b64c2851912fd1fee3208643143113663658a0922da32d435783ff0d9a208c3658a090d42369c8ba89a10b5a41d48bb84d90ff545de35786cb0b5a4b7486151758cba28ba8b6c99b1f97085c690d06325ad32d665a83ff05e214a43658a090cba339265ac9950d9628242948b688c0f1abc1ff86cd10461a842d68cb525a6181c78784c31f9634828a9c6430fb50bc619782f095b334a49eb8d0a94af2b6483a481d8d9a208c35085ad20ea20741cc8a56841b083416c514d971a4d045d9514b9ad232228a4cef305ad451e2d891f2a273014491892f0a26b085c83182d69c9336447248e689ad335a48ce83b7189d44c65178ae3131927be28e89ee94af130c76649a19342295a891c3b71de543a679d8f0501a132266a6813f191235a26b9cd7304f143966188b1c9b37366c0a1479f8c7e1e7a86dd03d1cbd418e3488d1a93cf26ec42889e69e2345f432a85d90d3649947884ff197e22b3469587710aa6349a471c8e3181a3a646d58ff087d723341f5816b0d36048a1f4d17d0caa4cc499485df07920fa2682c0e91a09337e0778cde92a31a544a850398d96054219ec32f067933060628cc09d2b3cbc74a4cc5998a32fe8ce8cbe9fff187c8d74ff5a33a40e2459c569116505a6311816888db0e3c2364d0182163402797c5b31fe9276e04689da9e271ba4780c27f1bd71cdc13e4d9d858a3ffa078c28901e135b679a8f2e9a0b03747894cdf808e37aa4a8c69912a107961f881e4890f059c2434cc18186418a3a2c1670e890fae8be83ea989f3c04805463b9cd218ec6924bef80ba313a560cbef06720cc45604a7d866629f25f7cbe706662a4a4f7cd9d1ada337a4d5c335065e26aa292cbef0a5214944f74bef93e214c46824be197c22fbc1988cb497c30cd41978be093bb277419b832f12f526b666090db0a3a25f419c89ac8aef15dc56750db97e20ce456649dd92fa0ccc4ee4cbb959e0ccc65d4cdf9b3a32da662d19d1989330619a833712ee147454449e39982143c29489e29983278428e8cde95a7436c660833315a53ce63478f38a1b70cdc1978ac0a1b314c428c8a3aa19b2bbc6188c7ca18f1b0c34d85fea18b204402e83d2a183048c8f050b98d8642d626592e8a1671a7c40884e3267942ae83f8ecca153132c451896702723cc2852d19d116e40dc73d50a3840e0b548fd85c68a1301fc122c2450a1142762a989b69903154c1904b7f96fe15742a78aa496ff32042a98aa0841b1a745bf820ca11747b484550999cbe327a808c033202108361638cc9041a3bca848c2a5250d422e9098db6a10b156450b508186421ab435792270a5e273a7e9d2111fa6157c6c9507f877e0ebc6648ec71ca541b61ff87daa0c3139c83084eea0cb1b0c26587151d5541862668cc89ffb14a45cd49e58836279420a4e9794da0ce45944d5f9ffa299419c8b20981f14a45cf4af195e20ce46074c6998d22af419b8cbc98d30cbc1998ad0933f16c493a8d5e87ff267c1ff8e970c1e31a2524ca490ab2262a7c0d2bd1771267e74b899f07fe15843078cd3273a40ac6394ba58a3a2e924d0c65d14a9267e1ff8e970c1e2e643078529133d0ffe1ff89a09af33e049588b969423284428e8d789f4f21ac1de93d51d9a3e9c82bc1391727133476849a19d2e1824300899b235e26845c94fcb8ada42aa7a5c3b91d6532fe09f88b7197e086c7a5496b92de)) (q (ReplayFast.packedGroup 6 0x14c428c8a36923f361c28e8a1890f321e42af8551151521e65428553180d2146428855f0aa22ae2428ccd90aa62aca40eca6f0a9e29b23fdca710aa62eb23fccee5125e31823fbcd9111923cec06881f521a23c8a3eac81d0a5e14a468e47cb98ea2a7c2a88aa48d57084c00d4685812e024c8bf45c18fea1f542e0868509bd1a2604b809304f901b681a806d07923baa321c0d5049d181e07b80768aef241c720827e8a4b083c15a44d98b5a170490b868885e33cbc7688e94847f1e1483f820f1151068e32991bb274d04be09781a313ae147429885290a5e324c6378c85194631242b08df51eca31f49eb8399195a470465441a3825e068c1ff89f906863a1c0d1812f13f20cbc4f441a3825e0ffc29482f10346348c57c833715b9068e17881a30a5e14c409786af07fe08fc366882b0f5a13642928c3115bd14966fa83990ac21abc1ff86cd10561eb46248f6527ae433487291c118622c6226cc6af07fe1b3441587ad18622c4a11fc12f1a1e34d46248f650ac237d468c8d3927ae0e6411f42f18a5204bc1ff86071a460bc4671423fa38234da0d1c5290a3a04bc35783ff0d9634b46d686cd10561eb45048c31160504be1ff823f09b2068c29289d5139a1b2c09786430d5615dc3ed46ab8a9e2742321c9c7066a3f2c4d4452589b208fc0d189cd138e0ffc2928979066e247a292c4d9047e068c4e689c707fe1aa42d6864120ea1b3448f90c307320e8c4118335040e272c401863b1351068e11f84d9138e0ffc29286ab0346272c321860712f20cdc3fc46ab847e13644e383ff139e1ab44e88c830c7e181c4bc83371901149611f84d9138e0ffc4ea860712f20cdc35486410642154c4e844d9847e0ffc294852509b231542bb8aa1066e2dfc3ed44d98a4a14bc298851d047e0ffc26c87cb0fee068c355856127ae2a746218c63066e454a355c1a3154e31ac8008c77066e0ef4321906506421aac65047f78a3a2a8c19b8c8b0aa6320c31f87da8f97315c6298c5b0f3f15849eb44d98a4a14bc298851d047e0ffc3cf87f709b237d41cc87cb25d631b23e5cdf507321a8462486a90d9a41d44118aa91ac631e226ccc9f154e136432083370a961f2c19083990d56419465047f78a3a2a8c3fb855319151fde19b8c8f0c821f6a3cfcc5718b63d9462f45258a52181c29245778c7e274a292c23f1681136664f8c8d0c8240ac70c92db194108fe292823f09b21abc1ff879f0d9a208c3cb85770fee1fec42889928ff726bc3338fff13791fde26c85250f3e1abc1ff86cd10461e5c3fa87f70ff60cd43228e5f09b623544f347fb87fe26ec4d5891e8fef136411f85250f3e1abc1ff86cd10461e5c4d9885113c11e7e4ca852587fe136411f8cb50a4a1abc366882b0f5a1e7c1ff86af0d9a4cbc415479f8a5230c45434577847e266a292c52916d208fe26c86af07fe1a8411f85770fee14943cf86cd1046209443c81a312ee1fec72f49778c8a190c4d848798d5e0ffc36688230f3e1a8443c916d279a27fc45fd3d91c224ec41e19057274921e635783ff0d9a208c412879f0d420ef443c86451cbe152c2738ea9023a13343fd93d91da2384243cc3ff0f3e25dc4db85531cbe18fc67f47f7980215de11f84d90d5e0ffc29286cd10461fd42bb84cb228a1fdc4bf87928fef1e7c35783ff181621e472f479f866e0cd44bb4577847e136435783ff0c0e26b43cf916d0fee15da3cfc4d9047e181c4d683ff0d5e1b3441187f50f3e191472f8879117e081c8e789a0917f456434e86cb25ad21e6366882510461a843fdc7fb279a154c50a47fb930e4d044c0479f92ee26ec320909d1cbd181e3658a088aef463c51b4525932a08fe26c86af07fe1b2c28e85310a5e14942bb82f10c0e15843cf81a327ae293c11f8ebf10820c823cfc4d90a3a14c42bb83ff0d5e1b3441587ad0f3e2ff44878d5a8f3f136428e85310a5e14942bb83ff05e2181c35786cd10561eb441286a127aa0ef4766811d099a1fec4d6879f0c8a0c8443c8553121e372243cc87915fe3b449a08e1115cd1e7e60f8a89184e154c3cf47fb8d9608fa303c3ff19d6068c6048ccd077a4f5c413854b1cbe0cdc19a8a8c8aef149429785310a3a136435783ff0aee158430393d717da1b344118797029632ca303c6af0d961a845f88d271a5e1b344128a09159a154c3e2457787fe2fcc56c86450a9615a42bb83208a4b14c426c86af07fe1b2c35086cd10461fd450486070a4a37d41cc88d520722a3c6248c0b207a1d4a292c6af07fe1494366882b0f5a147426c87fb1846243c6ea47fb8d96181c35783ff1579181e3658a090d5e0ffc29286cd10561eb4411852f0a62147426c86070ff622fc5ff47fb87fe312460587fb151e2c3c84c47fb8d5e1b344119075073238642a581291cbe0cdc546460798423e0458081290aa6370a292c52f0a62147426c86af07fe1b2c35086cd10461fd42928a0914ae3fc46fa839911aa2a3c68693cd18923d946a445259a1634a462491451a2a15dc9e68ace89b31abc1ff84d90a4a1fec3038655042e25f4366882310561e5c3d690ad12f6262c31f89ea92fb0ffc26c85250ff61abc4be89f10aba2774190863f13f5181e3fd852509b20ffc30389891b4e262e35783ff0d9a208c571917493131abc36688231316190432e91308c0f0ffc26c85250ff6) (q (ReplayFast.packedGroup 6 0x185a1d9c017167221e41d949bb896e306c26588cd02823cc431689931d1617624c9c62d1429210667089ba8a5b14c42968bc080f301e442083170dfe1b640e9869105b204fc3aa4841908201e24c4c80f07963824480813f11663e1c274484183a610c2407c5690ad60f2a1d9cd5f0fb50bce40789a680f321041798989132601e418883b3062e054499483c3137a0ffc5c249bd980626ea420c2f3131201e418b89930b1e2e144cb852f16f50bce4c483b300f20c5c188884105e6084c0a842f380f20c44018802107fa0c5c1798150908326241d98079062e264c31782131c2221043168db9180618041888b3f170a1abc1908a8315c126ee5ba8b25170a29a42af89b386721f6a2c7c31713750ece4c9807907fa0ecc4c489b300be3b1c16a858e9367264c03c83fd062e0c444668d8d02a1262603c8317136d25fe13b865891f725fc8a6458f862e394c21843b380f2264c1fe83b30b1d217653c86a1176a34cc5b0458f8b1e1a742668cc905b9163e03c831713263b3421844d582823eb21d9c07907fa0c5c4c982d50172007c01184eb09de135421840b99d8e13aa03cc9b30b1e4dac16f899300f2080c16b885d1eb602e42b086971cde0504163835d0766196242ec0b91326163c4c443f187e23cca2c7c0791326163c02f88fb0406217403c88fb132602e42c7805f0ac24b0c718821d05a6138c0fc90e1224e25d42f68e6f1343118450a48fb8b1e264c9b8813911f60edc4358ed091f7264c03c80b90b1e1c048a8862f0ac24b0c9c08975139a17b4737846110d31f5c9b2458f932602e42b0807913c204e476684cd0b1e080c7688ecd0d1e1c0436c85610d2a39bc2c78f5f12ea21a40a8458f8e023b3434784cd0d321a542b089e105a604e40a088fb04a607cc1a891130b1e1e1c6ae821c92f723f49b240b9817210c242ec21304570edc1ae4079932608ac9b582d70d2e01e442e87010ac239643148a09136e054242ec65f0c5a217203cc99304560b5c34b80790e02158472c897a80f3264c11582d700f219544bdc65f0e8318bc7f540b98d96264c1af897b017101e616b82c70d221a5c34e933900f209e44e7934480f30b5c16382df02821a6c34b936b05661d046f180791daa3a64742862e8457268411582170c52449c43389b79aa626f24d0c22b042e18a442ed263086326dc507422b932608ac2188215041e02641ae838d1d8e3b32218c22b1326083c10a809906ba0e347638793223e1cca1aecef3134108ae1ae8215041e085c4c9822b10ba1ba437686571c124e2c763843113a628dc31785f892ab1f5c433c9cb17012176107899310ba1c04767837d0d2e468c16c809310ce0ecc664485d841e085c4c98a370c5e255451b87d7141d0fee27283b322e63322115c35d042e264c1fd86f10cae08ac0dc885d1e2e3b346a7862f15a9278642284ec90bb085410781d9019e3eb21fdc99307f63b3c34a8ecc87f70854107899310ba29441fd80931d8e1e4c1ee43fb842e28dc3178a4f13c20fec4e5485d932612dc2b393371f590d761078217132609cc159926d14920d744ba85ed1d9e21744aa8a571fd60b6252bc273042e1394169847321821b1450a4955896e117c1d991731fd6268242ec99306ba25d42f6926d149e12dc4aa8f6d06e6162442e89b7a45626da528c84509d525564c99371058a255466480d903b1293e2b384749493085c3178a378dfe359a50cc165200521766318cc7143221722f1c5e50bc6412a50ccd410af234fa1f8d04b07e2413a50ac7d702a1282618b93cf04b927fe02e8fec93fb01741e84819a1ae20624fdc05b221a1a7c42f85b3043927de2e989d684b740cc7d7825b20850c9e1938b489327264c50549f587fe2f4a4f8ca5d0c9626fa4f3ca3b0af229124f0cf6d1719275e96083d093ab0ccc3f849d3a51e458c1be4183a51e458c0c149d18066008c0a1442982d61954737933900b211a42148de31c3e03546b949cf81aa03940ec4857896e215c17849cd858a1b141838351058a1b146ab49cb8cba2e0a47ec8fd17ad271e5be837c9237233c48d49bd934e146c5d549bb8ac218bc1e185cf1cde41e41b8807e90d3233c7a84403a36a3d421fec31110d10fee20183fd08120fec7a443fd9ea20ff484449a99bae15e46f343f787ee26a24dbc9b70a5a144c51f49b794a2146c6e849b3a462014416f49b18ca632e24d6c2dd0d3a13aa4d5c461197125ee18b86ff0cbe1b6487c868f0d161a4435e897b1ae20b6491886290ba64ec425b883c93533d4484983f1211d16de34d85b70b72268666482d893271d54380876d062e1b6435e8d711317197482c86670a1a376a407cb4d02922eaa212cb91084a2eda305c60b179d02e65b7880f017125b616b82d900b643b2355c3bd0c3e0a749a392510de20b54355480f97a62f4418b880f0dfe1cfc32f90f90c461b64347868b0cc229646ec896d0a22145c6dd8def22b23b342b0907f277a39ba05ccb6f17a60c5c37f90f90cbe1cfc36c8a0b0d161af44bd86290db21a4416c81410d1e174c10b93b100a212dc05c911f0e6620f47b68d4493133df416b4981a23e420a201d0931e9a100c843497f94ee0ccc5af497d9fd2085c5f782de92f70c5c37f86d90d7a1a3c87c85611d9a19b437949799b66154c57d491d9d163b8c46f485b923a216c28c885292ef) (ReplayFast.packedGroup 6 0x1a5c16b82d900b6004c38080791e521c744e3807b04264584115868b0d2a43b428241cd842e01ea0e4c0130e02001403c81c926d6073436382c5217a085c1068d9d12da4dca106d0c11be907360098701000a07341be807903921b1c162829126e24dac106830b03e6094c98485b123e63fb2129c1c926d601e43638005058a004c10693810615083603c936b0d8e0b14148896d099637d446f910d0b9a08720e6c07903921b1c162936b00261c040028373039a08341298df5217a085c860420d8d8e0b14148937126d636747f6896d00560c2c8a185b121fe16dc2c082b08393004c380800500f23ca410683fb217a085c3178975039a054421482df03910fee009800500f2073421483fb1b3e0b621fdc005002607342148203041a01e4169805b07f63574109860d045644bc4c98500845708ac6fa43fb9e5218bc1fd8f908a033ca4316897a87f7054416fc5010fad07261e581c8841b001416f82d70d221a7438a80788027001405f801280f718bc30b4013800a01e41d9820d26d6175c10b80130cae01e436382c505224dc400283fb17c6163c049807b22e50fee106936b0bae083c009865700f24dc426583fb0f25175e03c820d05224dc49b58013000a1b1c16285d712da47247f645d7899604e488689fb27b2087203dc099019e037403d846e8b6f0b147c843a1952e0e84562452d9636379c67d903b195512662e9862a841b306c009800510d608340028013093221ac316813905e214b224cc56700f2132c3618499221a175c3178feb05b247cc0a085b7043a195c8b945d79d6a0b4c8a3449985ae38443a04013800a01e41d984b7002618b4434401380f2004c1489371000a126416284b711be451c2db862f0fae248c32e89248933050c015858e8027001403c801307671bfc39f4183896e0fda009cc1b096e00142eb82df0306085c0a884990025060e00282d905920b7c10181830c5a0ecc76893310de240d20c1c00505b23fac16c82df00f2132c31785d309da060c86345d78bae1a4403c85db827242d22ebc00505ae175c10b852c8baf001416b8139028201e41018f7f0c5a12dc1d98ed1076e25ea2c7c2c5199510a62f48838884b0b4425243fd892212ea002c00503a6001418b8079078f451460d424580fe4ba4019936883ab10945e9400586ee0c5c03c824505aa00140ea83c70d263cdc31986f70cd20dc403f86310c2e085c75a85d726363b1437a8dfd0c690f1e002824505aa0c5c03c83c7062e0de40ea8005048a0b541888079236e05441fe843d217a10a447e84c380be275a214c461100d0ff64c087d6878f3ad46ae8c1a83ab0014122831100f2176c10d82170ba617441e386950d161bac1b892e900664c3c7cc911c800b091416a80790b1e228c1b8800503aa0ff437486930e9a01fa1fec24503aa085c109821b000a163c03c81cd059e0ff418b84c3108220642ea8429100f233c7a2891a8c2f25d42f641d5848a0b5403c858f11460f2c0028317062225d448d8150800b09142c781d523be0dc416a85db042e0f1c79b86330dee19a431886352636061c00286f4878f09142ed8213043601e416783fd078d182e3058bd4878f130c1e3458f862e163c60d460d8426130e2d884c28b1f18341228317223e201c2c78617042e21063eb842887674b0c1d9458f848a0c444e78f19223e0dc403c84cb0c1a0b5416786c315024c3c8a3858e8c2f183430b87eb896e21a230bc0790996091416a82cf0d86163a306c317183609142ed821b0ba6172c10982d5059e0ff418b807900361bac8f9862c8bb70c5c317458f89d635bc02f939889871fac56d803688532e1430689bc878f0c5c31641e1822207821d9c62b096e26ea122c0790c2e21041d98d5d0ca6384434a868b0d261a5c3bc85dd05ba0f1c0a18117048a01fc98993ae8767210430b831700f2130c2c788a305ba0abc3bc86970d221a6c2148c0d049a224c1d989f507fe19745ea458f85a22104261861707fa0c4403c85e92392176c2ec8993225e1ba4854886889870c5c18880790c5a1b0c2618d1b05b9130e30b8079062221042c78779062e18b42d886c305a244bc2ee8db90c7a1ba4378869f1fda093426180550bd2264c752856d107a22b444f89af180922b64c18a01140a277c35288ac8b1f01e42c78df49083185c18b862f12ea17b43808967217a10f418880791342228c3bc8151108211ac2338bd69343185c18b862f12ea17b43808967217a0c444d087790e3a21060a8824d002e21024d0c43d062e0c4403c89a11be926ee47e815092cf0c5c4ba862f0c2e0c4403c896711460b741e582c902a2109c4dd4967862e25d4317831100f2259c1e585e902a226ee5eb89938e72141a4b3c2d1062e18bc4ba85ed0c2e0ff41888079119a27244b38f7f0e72264a420c9af183a149c4e14617862e185c4208e111835210618b83110a5b14b40a8449b80660f42036c19b00d9126624d8499093e2e3a24dcbbf09362e2230bc31100f2185c83182dc8c2f0c5c60d911f100e0f741b882d107fa0c5c03c84cb119a050430b8e8b1f8621e49d689bb1e6218f42e787d7108126ee88f837100f2132c18888070c2e23341fe81411d1621e49d682d1062e26ea43cc4e70de2177230bc141119a01e416883fd062e0c4430b89928a5b14b44d3852b1339185e3618f7f0dd6)))) (q (q (ReplayFast.packedGroup 6 0x606101812e829305240c08d5f043e060c605823b0c0a183c14e8b61192a1a84372879d0e361aa41a4818924450a7635089c3157e29d45a38539176108ee3508b5b168a29cc29c8bae831315b40c4421f8dbe152c7de903d1c320e644e185fd1921062630084f105860bac176821f0bca051438982a91ff9060e354870b0642208c22891ef1c4906060a4812f0306001426583bd119a3ac44e18df510f20fec346863c82930a740c4818104760e8460881488477339c676851113d906060c4829d03020b1c34e823b000a42ac60883a1029227b4676851719f108ee14e8181059231441aa815b06320bca0c4c29d047606241d08181064a00144c285ae84770a740c0823b06491146598865117150a7614e852d03020a7409780050d3a0b1c8558450853b0604097818304771a6c16482c7000a231c34e88788303060414e81830303233411d8181053b2eac5d08511134d060611d82dd0302050c96b8005053a14b67de8c0b1abe22b43ed432586aa0c6415b832488a3302c6af828b12150c9631c8c5120d508ee355823b074230445b1814993ea052458d8b0d155a2c1c57986a30692341a0a4ce4d064a1a8c3a8878f0292325c3f88c9c82930b0c1a4853902920bb2192c52d1956379c4d4867d069205c4700423b83020b7435592d7028224bc00287271abe302c35486c90f9640f442884510586183c366882310421e5c3c7832505d608ec10f82050e820a2a393cd5f18161b243e5834910a11b2635483210d4231cc3078b61192a29e429c8bb48d57060496b80050d560b5a179c2f3200d060e60686a907fe3ef44dc41818d920604605828b1792060c84089de8d93060416e86c913a618f60a092d71d1600141de85dd0dd21a7c4f08ec71cf2273c125418185ba4eec31e815b14b2189c5e4818117921aa43934a59a5ae18f416e927f0ac2189c5e485ed25b118f631e89d393a6277a31ed2d7000a0b740a08fa7077a3a2c2ee863d1abe277c527c6a10d520c8422886cd104a23ec32d8c90844b04d4162820f1c963b9c1128d2493e333fc31f89f08e6f204445b40ff8caa15cc527873701fd293e2b98fc3149e190e32183da94af3b8420e4a518ca616c44ff85dc949f09e413b865500aa366a526c0970126033c06d8dc094934ec470893d9172528863298a210bb126d64da917884f70d8c130827a945b3e0c70941e9a43607a24cec99d1453269c5d585171781288680a862c916f4434714447188e2493215fc525006d02d609f8569180228847b481cf016a44cc45b405780ae0afa45bc057116d288618188cc942b2d542908b58941f27a42948ce29413365c5108d82940333dc29789ea93fb36843268df693f72a641988a7c87d3085c8bb862d07d127d64fa8b0d0aa22bca4fac55f0aa6363a4f1c61f276d261630f8fea8d6f192c3238b308b5f1adc5e98bcf169a2d8c5d58ba117aa16bc16184c50d4a38da4bec31912f908d611a8ef127711ae64c2852f0d711aee3268d8086bb048c16b820f06b91ae628e8b008d6f1ae464b86b719611ae635c86bb1bb91c9e3938c0b1373357c19049b5937214bc28a89b4937326e428e8c20933b4af45d1851d133927864e78236903b20742a9855d172906061798b911672060453d49df87422ce45db8a7b0aa62edc5e98a7b17562d345b18f891721274e3938be507fe304c449864b1872278a4e6cdcd0a3a29324e5c4af23a1271e0a08f7e8cd33da4334925e9387233485c41499b96052452349bd88aa105a33fc5610cfe35824ddc3991d9926be8be8e8a93430b448594987930e4b441fe874c93270edc664498b80ca3f8206fc81101bd261e3c380e71bc1260e02a81429303050456b8cc892f7193c54249778d9625dc76144d58272050401b881109a925e61c885ba8cff4b443a643c78cfe0f1a4b3c9790aba153c58549258aba154c60a466980b219a2491cc4b1f19246e1dc9374844f02bc1d682269217335c7c0860f2101233e1d78cc8915b32643078fc691273f1c698484193a227f240cce1908611d3629f81d68e83050428046f58dea42541fa8f528e2b0f2489146f588020f9c7aa4475a2aa11d2334cf69016a034c1ab435b81d20d6a30bd05920b50cfe19f8349188e32da306c98b20b614346ec86611bbd175e9e582788b1f4b4c1a08343188908f6472823d1215160635186a51451140676390aa88531bf436c43fb8d361a747ad8878878f1a8c8cb439d9bde14846dd42df9b2a14846c042b18a522842139cdf90aba153c4c34253833a11d2106cdb514bd072628e852f1b09060e6ba8ac10cb62a4203cc697004b0144009d23105b900167df801303a60094009800523ba453c60d40258026074c00280250d2e0b5c03c8217039101e603c80050026009434b83c7041a0b5c37389d30c521a4c8944025800a01e40e49135000a01e41d981c90026060c00e802f019e03748ce80250c5e05441e888fc8307001400981c904ba094c0c1425da016083c10a90048307001400981cf02a2072401a80330046060c46490e9004a03a412741838c5e060a129c1c9002600141bd8c1b1a9a09cc70e41c983921bfc03c80050e7d07260e48013000a35a460d422b8cba28b20e4c1c9000a01e41d98c1a841b1afc12e41cd873a401a0e4c013000a3222009c00500f2004c79481c90d2e0b5c0e680050392) (ReplayFast.packedGroup 6 0x96440b830a80fb3c242f8807c805f08b40e1401d803a00bc1e89336848b1a743b9422b8b7a17142e385ab0c8e27f20a5c12f016b0ffc01481d302960f5c05a8215041e00a4115919d0ad204fc7bd422b82960f5c10382df0d521c2c86188230b5a1fd410382df0b8e0fec1228db70a5e08aa122c5210746364a05ac02903a6052c01480b51af1052e36580290296074c38588230fea00141ce83930442191c12286e706f20dec6c888c9040e083c10a809705e640148318538848b02bc32b856b27a6432c76491a304890e762b5919d027e3d2a0a5c02903a6052a053c4b1014d052e38588230052001476587970d96305c4c78a150ed6052c84542f39da6473c1ce4181a2d61bda014c029025d05fe18c835c80530ffc0144171895e0ee46b08ecd0f0a230438e846e805300a40c086a902e241d41cc800502fe0c9c624870b1046197432086a307920bcc9b78a008793321c4c643278e0242fc766417f82e219740bf870b10461904351896726de0f220bfc1710cba29e20b8c029030229dc19380050e16208c38090bd217e05fc8ac851502e2283a28acded19e236c42ae8e0c830314540c091ca8a2b2cd40c0c5150e16208c3b88553030219745da41818a2a1c2c41187710aa60ce401481811612152c00284af19360d24787856d1d49145638588230f2e299428a8a770296298a28aca930cba2a520c0c70b10461e5c0c0855323de1f6c3208be6864b1fec2ac920685e70bcc2a6855316290bce6f28559161500a62de80290c3e0f1c10385150dc216f401483250d461aa438590c3104616b417945158b7a0f1c10383250c0a14541e046058b7a306228ac3c7040e403c7e9402987fe0f1c103864d064a1aa401485ad14ee4db467a852f13d10cce28a8dac864b0ccc30f812f000a0ccc1e386a1064a083c10a8c190c0a1404475892710e640ec47c460586660f1c1038c190d52430c2d68d7f0a522872192c3c7064a15841038c0b0e16208c3fa85c707323b3434a92d8864b0ccc350870b104a1814371832515e118161e3820718163ef41e04333825e0ffc30286af000a19341e382070d4200a436685ad10461fd42e383990746362c1e08ac1041e08541998df50a02252c4ad888113aa2412199caf90666338a302c0050c9a0f1c10387cb078227ec10782150c0914e601985388c0b1934354870b0052208c2d687f511e6171c28083a319090f1e1e383d70292181463443c78292181481e83d7025e334c1e387da8c0b18f430283d713de2772302c63d0c0a334c1eb867d0c86132c19b832f13ba2b4c3549075137614bc55d467d8cfa0f5c31e89dd0a5e32ea11dc23b1e0119f6302863d19a60f5c3218df507324bac56946438c7a0f5c4ee85291d19137e1d184de8c7b181431e83d719a62d9c3d38b528c7b18f42a8855f14dd18f6302864d19a61f6a30fc60f171d18161eb812e85bf193432382de8b8304ac2e04525804214922f2c2c520c50ae62dc82b887d7085c1f545af899a396a0b4c16916e5155630f899e8a7300bc56d452d8aa63e1221cc1ad0871143e60088d888a3132c78543d787fe00141eb90a503a6114432e839288a30f5c0e98005214a114224ac9cd0a2a14bc51d4451a50a2ef21fdcdf30a4236fa1ebc14918321c2c41188250d420f5c0a48c1910b90f5e32e88fa856b00cc09a82b48793339429489ea878f052460c43c1878e0c821d0c33114290c9653587c5164d057e0a9815e814703cc05142f39fa62bbc9b78cdc8477015411d42ed81d2456a175c22d061d0aee2658f7907920edc48e42b985961ff2158d1ff04990aa698b807e853b2844158850f14250a4e20685a684830ef430f9250820b041413f422f8482356c28e8a0c83130cfc7c783d7189905e614989368293052407f8cc502f200144f181d3045d05e60a4917d01fe060c0b58f11198a1b2c09782c51c2a499472481790c3e1b1470f83cd0eda1a541c6829882f31b2c0a480ff025e39241628e1522fa060c0b581791e22331432a862d118e10340c4931705320aa414e822e855345741148e0e853b1b1c1028247053a13ec996830e853b125473f42998d8e1a7c28282f700fd08ee32185d6843f0d8c20b40ff8292087c0b585b50d360b7436585b10d1a1a4c1f5823b01fe3574117c3930cc208ba11dc65505320b744be80ff04760c3c08b814300aa37ac7e1421f8292087c00291770ef219541e083bb0bae4ce415c824e843f1b2c0a492f100ba195410f86930d361a342d889af0b6a0fa408b812f053203fc187823b92ba4c4c62c8422843f1b2c0a492f122fa4ed410f861f246208ec708871509c604bc83c8edd00fe03344ae83db16f908ee978923112fa1de489786c514a23c4c762807f26260334211421f82921b2c978805d22fa0fa44be87790286045c3f181898d9628ac3308892829305246628189040714a48f14189973a19745cf41838d3616cc2da900883032d0c5d98b2d02962d5a0a4c14926d6179c0c083ff103a1f6c4f8852915d106060a4936b058a38440c081890b62494430f85dd0dd21bb43789147130e48aa0c0c149077a48cc708936b058a1b2c0c486c50b6241e40c0818283130ffc0a4936b0bce38444718a4e830742cc978418180fe0aec98f414983021b2c1ff81491c2204bc002908d14421a4c6ae8d5f0aaa1f6c7cb86611875)) (q (ReplayFast.packedGroup 6 0x56e2b486d30de622cc966923f099a133c02f83cf08d63da2070c0050632009435e8273059e3be413982cf012e02e4070815b02ba4a4c0bd40e1800a0d54028819b00a20382139c09705ba0b240ad8fbf000a09cc33e86ab0cba282a139cf8f132e0bbc2a7419b8dea19f401c40b9812e001418c80250d7a02e436a86ef0336330c274419b800a0c6401286bd033602e60c4800506321b4c012861d0172025c1398e530f0a13342b0805f0de60f3c230867e84e7001418c80250c3a02e4028809706aa09cc1818f6302b647ac07086f5067e14342c740e186aa3e3c0704273800a0c64012861d01720b3c02886bd042a15cc5f1800509de3dcc171883c8173025c0028319004a1af405c86d50dde1bf416e869d09d21d5205cc0b9031300140ed40b99f7e001418c8189012e22a4164815b004a187417780b90bce13bc61a867d0b0200e413986ae835f435c41e40b9915218740028573079602e42774189812e0b72070c54f132d025e04b813f000a0c6401286bd0336001418c8025012e04fc918937905aa0b4435e861d0da612940c480e1035e4e0c41e82bd096e4f4c28d90c8857b1af4918813f094a20f49c180051d7613849e9846727061c4a0d7c0e1027e18743aa813f0d7a129491880051d7620f40d7846727a60af4126871289c306744bf42bd8b7245020d7cebb0cb21af40028a4d0a7617fa0c4c097027e001418c80250d7a0b4430e84a50da648c415b86c927a60624674883c8313025c070c13f09dd025e918937905aa001407080db019e024c04b8a4d057a226c306884a821b0adc709810d0bb103860028319004a1af42da80050632009416882d526f21b4c0c486bd119a0504497869f01c2186427088cd028224bc34f84e3246200147b9839f107a1ffc08581af04961c4a270c0050d9d038600281db0c3213840a09231000a261c33f861326c203845928f8f06aa0e7c680824b0aea227c39d8a028313001418c802505a20622367c39f21b91b26074920a8313187435e818909dd146e233871283131294918800506aa02e637a851b0071009600280b90d2e00941aa863103121c2205cc86b017119f61aa854f0a37146c19f460d8a36227c595454f9c0a059c0b18f1a89df2ddc4cb851116f102e605c8005063218a42a784ef2466183402f82d50cda3d8c4eb93650cfa1a3c1ce466d859e017c107880f131204f49e986cf17c518362a780b909de001418c866d0c1914e629c81a48cdb18a4919866d05ba1a44002867d8fae1b5437e82ae8cdb203c168813f094a0f2c3678ec908c21f5a306c0050cf9177e95c931c8bb303a40d74277a7063bf413b454f81724d942a784ee8ae71bf485e449b803e126a2a7d2330c5200143eb81db1ee6435c23082e286471a8c3528b98862b0c541918bcc89df02e42b985d900a2153a275c4eb09de1a3c37786d48337066c36a45d9935a001418c87550c521bf436a869105b915ce05c85728b6b13040ed4573a462153e314880726c90f9676681da855f1dfc841429f83060b742ec8691244902e605c8c0107c902e605c8005053e0c6415783e58c1a4d92157d2330e2a0f0c16e85d311321faa14fc0b9000a0c6414f82af0dfa1b4c42b81390ea90abe157912f0ca640b2157c005078613944c384b6853f001416a82d101720c6414f86ed0dfa1b4c36785d9102216d46648754853f017416a800506320a7c89786531d821b442e48fec853f48cc27286f30cda21a20cdc6fd0ea902e600280b9197e0d547df854e81730f940cd821b042602e402880050ae5066e1f28005055e066c1aa85df053e153e2a793648bbf001418c85df05ba1a6c2ee86f126ca1d546d2874c8d5f204c4f943e5800a48c41f2813f0ae74d941aa854f8dea119601c85270b1d0f96002831905aa177c918937907ca2bf435786d1096e384432985730de611942a782b70e35177e37686d30bbd0f969bc82d5000a0c6437e8afd0da21abc37286c907ca19547e1827d052e384a364c6fd0dca00143649231056e4eec38dd36513a2440c3c4871386aa1bd45ec889f00711b9632990ba8d9315844d889868d5f48c441e93648cfb19f44cb419b833613ba355ca2f0a1a28f20b5ceb7042e1a6c0b5467d967e2d945a8833d16f1190e825848920a108f611e897282bf1fbc02d821302be184200bc62b0022005a0e7c1cf218a27920e7c1cf21e2295a31ec5d31c29187e4d28991054a2652302c9b71709171610b8e148b670b14360813b0fde04e40728e148a9f1954780415f8d321a4c2d986c71dc6057c01b4539836a4c72166c6c7059910a636086fd0dad0de636084288303060433842df8272271a0fdc6c506f1070e360842901ba03640e1858b1bf5070e01681c30d820b7a0e1c1c326e104ee162813b0fde07ec1078e1485b70b6c5cb854f17590b6e2a692be83870b1436086ff1e6a001439f862103f504ee162813b0a420b6c18180e58386205c896830901ca056209dc2c51c2a1fbc09d813503de070a290c57303f707ec9848c67038507ee184830703f6391223ac475096d1456323864f166d0fee3308b9a80cb001c032825f1fcd0b361669332879324ec21d413d8b5e3bd41e2813d09dd0e7650f83cf09d50dee10085d686f3479408b81c285e74f2471c42df858a00ac06c8f091b51096636382c505ae083c3f789d112da) (q (ReplayFast.packedGroup 6 0x3f9438e8055033a0f7479980a3008204940db88cb21da0c9c0ec40a3813e010475780a307ba0674234846b0eb206dc50c409f813e03b4092ca191e6503b6076904901a70104174409f813e47547f28295036e056400f80d28147059c7f2409f9f5e0494051848101e6412c03481b70b363f940218e512032061c0ab810f0062097c82381ab1c46410c14b809e84bf06dc0ab802b06e60d6c76b4125814646541728faf01da4124092825f030a3f9402182cd09e206dc3bb82cb20a6412c1f78e63209a3c140298f330bc63972172c0ed209204947f280411c7a0a560b38f3284bf06dc020937103ad03c675780f0824b03b482480a31d5e21ac03980f1871e0e4446d407380ba465403940a381da41247d7804105d23ccc01d80a3030a286420381671fca47542f4820d01e2414c36d8cd3024a2e12106c4f11d5e21dc82681ad9cc6412a078c0a3008203b482482e91e66059c7f28193203228648ea85e90d8e13c408b8407030a3ebc01d8063208a022c8258e63209a02640fb84cb09f618f4828900b27d206b421f80f083ef02648258eaf09fe217c286843f26f5028e7d7804101da41241748f3300763abc0fb83e31432059c0db8fe503b2075c8ea85e900ba43b42c887010f3e132c36387e707720b449b588ff209a094405141f7808203b482482e91e6628640db81e5800a075a092c4970839046e0ef839321f20832076c51b1f5d034e02090f0819f112430140858082021204fc08b0492094404f829524290106085904f09de010418f869b0d22034c75781031e6607940769049019e035c06a8edf208a034c3ca8faf02063ccc085904f0aea1304557872124520c7c06a87dd129a094412b9033208607dc12440ed819e035c06a8edf208a034c3ca8faf02063ccc18f86910d3a1304085904f01da3abc224812520320b9470387dd030e094412f8fe52066046c02d885f11fe0dfc2de919085cb034c0818f3300820c7c34d86911d5e079671d8a18824b034c06a80d70f2a3ebc085904f0892033c76f904502063ccc26081250b021f72092c25104ae0492037cf3326861c7c8cc8c292095010608184f100de4124085904f1e66412c020838103c901be085904f0aee01ba092d25b208501be037831f0d221a74282831f0d221a74180812125d101be278831f0d361a4434e84c10216413c06b80d5019e3abc82380fd1f5e040c76f8f33208a0a1c17281ab2032412c2c08aaf0e3e4664037935506fe41349298125087e14322c0c1671c6a3f92172cf330076022c26080ed05c90c7e18f80fd1f5d15de23e904a863f042c827858120920c7c28dc85520950c7e2bb80cf01ae146c06a8edf208a040c79984c1063d16062bb80cf01ae146c06a8edf208a040c79984c10b020c7e18f87dc8b6b11ec82645818aee033c06b851b01aa3b7c0818f330216413c0698eaf1432059c7f28e45022e13f427d881110be143482545778a36042c827843f088a1124826937b209115d621f844526f64132286d0452066143494a894c8a4313c49aa451b8216413c277d0510b2a414407e8faf0206146c277904c8a37040c799803b0216413c23f84c11076042c82780d7087e11243ae90488a1b3ccc679903289df3ccc01d810b209e11fc260844510750c7e128825f04ae0c7c81944c1821612fe827847787da412a211c93d20850ed61fa904a863f39dc821430d9e864062136cf4f2031099e35186470ea1084618b8a3682f3195c3df413b862643cc05f40cd8d820c4c39f813a816f1af436a40739dc60c32022c693008a085c9da40458dd6037421f865504a201cc94e80450422099c2e9826d262611dc62084970e5a1c248fe8707272a1bdc31a848b008e18dc18f404580e64a7406e8f371d021a5c349868b0d2a10fc32a825109820eec1da8577272a19c43418067084609fc31a80cd008a114c05b870f035a05e2211d29d0d06019c128846304d21c3c37b867711623a9c5da40738d26404c06e8655042e09f476d842300e6390406640dd81ba085c7244183a1420d5a06ec1830132033c06e81d301a234941dd84be8307195410b81830bba0eec0028e4889c315a409f8eb289831774374869e891313fc28384d3084d11ce1c1844708561ebc050406580ca262a232c08f19dd07561eb81d488671c241f38706878b00141aa42ef8d7a4882175c0050e050b9e10b814885c70c4c01240d98a421fba05cc0d909961a5434782e70c420bbc0ed839f1ee6158437e86d90f0a10cc171831d1dda0f1470181b91d8e02e434e868f05d510ce37e84cb0cfd0bbe2b48f6e85cf1a3c2608f7103b5036606e80db01b2033c34782e70dfa1b6479c8313109d0b9e8ce843285a34dec21a85a685933e4c1738fae824b1a7c88681251e450af603480910906482214fc6c7108d0a6e376829a84e74484283419b8dda0adc95c8e3f04f905ee02f80591e0105762b492cd2472133c334409381260264239415b877a32fa070c4fb09fa443204bd1c5233213e424493e500c10096002809706aa1a5c34986950632009435e815b1ade03820adc35526f248c433586310e1213dc19f40e185ba014431884651f1d025e0028319004a1af404b80b91a8e03842d8861d02b60b3c661869e82b7187414f40e1812e001418c80b9004a0384459815b1a8e1af4275805f0cda08740f781f90bf5) (ReplayFast.packedGroup 6 0x1ef488b81152032064c042800907c6412c9aa87bd222e045480c80730231073e0ce8fae813f01bc00483e3010a103c799904b013e400c27b81cf209a065c9aa8faf0f7a040488b819902c1073e799904b200613dc11c825e813f3abc0208073001201bc206886b013d0386248858c813f045c02e81b721da17a48ea81df0d8e0b1470a88011eea0d3c0e7406f9d5e01bc824805d013e41440dd81d9022e17a48ea86c7058a3854070881103ef444c2c541d9a006413c2bb81d903e313dc82541d9a09607640d482d283b3413c00483e3010a00040a6871f24fe181c799414da33247141ec80150299067e2788274813f0104039809f2006045c0ec904f0b2a01bc824805d010a3abc0c9819f0bd206dc8ea901910c20b1470a80f11eea20040ef8a4107a60dd429e84572099027e27a8145209e16542b68085013d076682785950ada01bc824805d00e60214876900309ea027e2838a3480df010404f81d920a2413c037900309ea0214076904a80df01040db87d300dd076693f80410376413c037cf3300de07620eecf33010a207a076c3611851034e020843f08920f6c7d7406f810a06140ce806e813f40640c981f080df381c7d7400980e6306c039875501a600248248085008213c4871904f013e01ba069c04101a61cfc37686ef0dfe0bcc828800900823abc0768595209e11d41118055033a110a076c085001241242008a0681a701cc3aa400980e61d54278904b010a01040fb8f3307ea083421f80ed222e08e4827847d01ee002490087c10fa21ca42508aaf0b2a3ebc828819d037600140ee4009887e412c02e8073010a01049aa83d9209a002476280771f5e1c8406992292032028408a818504a743b48014239810a118c2298faf03564132106d04b00e6021499e838d04a641320fbc05d0082020a076c725010a0fd477f8aaf209e118c7d740d3832600147f9407380e6412a04fc041267d01ce069809f209e135c042804107da08e427884cb05ca045c14a859520a248c40dd80ed0bd213f47998faf10a60764141803b03560614824820d209a01cc0fb42e5847213c404f904f01a6010480182e505e74cfc79942e5810a3bfc88b811505a738d480c4295813e413c1f680d3010a281a11cc09f209e0fb4069827516f1034e04f904f09ae0f8c14a80d32092412c13a82831f5e412c069904907c6027c82784d7010a30a420b87bd0ed214cc2ca9051037606749d940d3852a034c1f1809f209e135c1dc83af08223ccc8258239059b09d40428aaf0e4a1da40d58533209a16549299050852b034c042804109e231248258295104e38f41d78f3307ba3ebc0d582cb8876413214ac09f01a6412c62484f107c6413c26b808500820f6c7d78283209210447998eff0ed214cc2ca905103760762141cc29008e1124179427589e613dc8288ff72005034e04f841d013e034c20a41b9901a3cca051c0411019027e020809f0372412405184b920a2412c1f384f308a22de2051c1b904ea413405183e320920e0c26b84f11c32251c7d78047088e0e943d8919926aa412a13ac09f04bf010412f40a3810a161405141b9813e01040dc825f891e12f20dcc1b9081e3ccc04f80412096413412f9051092212f212fc08509e6094e0d5823987ba3eba0f2c5430a6906e625b809f813e412a0d5c3f5032d058608a9018813f027c75789ab02c1069e1fa84f7032f12345574161810a41243c984cb063a38d48ea90512032400c27a8361144d04965fa8a3e813f027c6248085063a028e8879050813f159c042809f08a6413439c90511c6a406429e8a41140a14ac2898a4714660ecc157409f8dda420c2478253223d0216020809f209e02147998a1902ce06dc7f291d50bd21b1c09280a303be453c60d84cb1a0a420a051c041010a3ccc50c81b702ce3f9408b85e91c66406409291d50d8e028c7d780ef013e413c757859f20a207940e990d702c238541699305232a3c248228f751df241241448717209505862d185a50b3e37d426584611a0a1e1a092c0851e6628640b38fe5022e06dc7198125208a02147998a19036e027c8278197095a01040b08ed920860a0c2cf90510b22059c7f291d509e217a40518faf01de018c75790190872413443b89ca82c3027c8278161032f02147998a19036e059c7f285e9022e4c140428f3302ce3f940208a19036e07640c99019033e06140ef91d50bd21b1c0518faf007603bc04f904f1d5e0d3c18083751e4e413486a90511cc211cc8248461218a175470a4125824a465404f904f02c3167c0428f331432059c7f291d524ce17a2092c0851e6628640b38fe50bd2045c0db8e2f2609021604f904f024a167c828915f2092021420990532096289c3dc875b24fe05bc7f283a920650496092927f1fc9049604f904f22be4124020812b02c6137480181b721ea48e409286ef0ad6065c80c8161209a3e0c793416181463ebc2238d7b1afa14f45049051220e1b62092c12b02c6400c87a80a3034a047c7b440a3824a06747f281670145049604f904f00820d8c799812503b228640b38fe507ba12bc076412586c63ccc031809f209e04048248eaf034e06d40dd81b9036e40648289047200602340b08fe504ea0f74822843f08aa03d4143904d0706121411c842a81470d8c799409f813e0d8c05140ed800a232a051c09f052a))))) (q (q (q (ReplayFast.packedGroup 6 0x247f28f33007a0214039904f080e165423f807727ce1c7c8cc904b09e61984490407380123f94799803d010a01d438f9199086a4124035ca27209500565ef9018801700247f28085209e0054035811320320254039805f010e3ccc00590450102414c2048679121a29e45c182511c620ec46274081801641140438f33002a01cc02f80850ba60fc43f6825104ae108a005c08707e2021c04082511e660054039805f00123f94035800b021e413c0798043010a0714557843f088a1c8c826838d1e0a494c0fa9051208611fc70b904703661192043c01500e6017c8794073802a1edc03980819e6602141f887ec80d7413c0048fe50086021423b806b1e664a84557407384a2026c020807321be096a035d04f002a020423b80091fca010c042904b00d610fc04381310e961e0c9bd905109e616542994087a09e020400a838d00d610fc02984d7079a104404390530ce6413c825847d08ee03cc0048fe5008602143e7408789ae01042c88595093a41440dd811a80d7413c825847d002a11dc07980091fca010c04280a10e5e1cd490087470ef604c4250850b07be01ac20885e320a5020600a904f01e600247f28043010a0104826844501421cbc3a3813101023ccc04f83e3010d027e0048fe50086413c826844501e6028439a877b08f6128428581ac8103101c0e24015a09e41241fc904f209202140048fe516761cbc3a380f309ba20fc00a80ce80e73ccc819808525c64112037c04108b2399c04c838d04ba44ca035c041010d018e0048fe50226021421a904900ab289c938883e808f3ccc9a18721230a04ca01dc3ff146100268258047209200ec0048591010a0f9c02a84d70ac2139c08e8063200613dc9c987d9238a025c08a830d20a1018e0048055008e37d48ea40558076018c7d7805504a601cc0208009008e41241f384f700d62de4257880d082d01ae27b814500e6010401d80631f5e483c32b8047209200240428eaf0a0e160c0358599203203b4827406380e6011c82483e70012018c82784af00de400c27b8b790b3e141a039c04100760f6c7d78063209e0024037900300e6167c321406f80c6413c023904907ce00ec0048085127e3ccc557871f2332289c0374073808200ec1ed8faf00c6413c023904907ce00242c8808509ee2fa43de87c10ed21ca429b8aaf078e3ccc39683ff20a5018e023904907ce00ec0048591008211f406980f300c6128479987d10fa648049ac9002808f00ec042904b008e413c0808faf010241340398f33033e06aa039c04700e502060238435209d011e825803b010a01041f680470fa21c8c04f904d01023ebc55781b8810311641ed4047a096020406083ed08fa125c02e803b0012164404280a31e6603dc02384a11f5e10fc557933d07a61c9420e87690ba60f1c0cf8536818300ec4e8409f87da48040cf93548103412c1f6847d007600242c8804101020e342d7904d1cce3ebc0798445013e128479987d101e24804290408189ae412c1f680c101e23ccc07b808101ee0fb423e80090b22011c2508faf087e0b32078c4d720960fb423e80090b22021413a8b790a66104489383bd0fb2414c8cc812507bd030627184d720960fb423e80090b22021427885330fb21f0c8cc87d126aa4134785849324a61d7c21f8faf01e6128204fc085080e2abc394877b01de00242c884810941011e01d8101209e01041ed80090b2203dc2038046810307743e84063807600242c8808501a64d0c1c58540807700ec0e74047887e11642da84a0807749fc799803b008e41240c28009010a064c0e581d32032018c80185e923aa13c4040904f01e20fc40e2843f088a0b2a040c085086a41340d5904a80c702140d480630b3e4144121874f234205dc29e84352099018e79980ef00c6022c827809f0aee020204fd04f1e66021438f8407155d02060d48085238a02043dd87491dde0a041a382e106a6411a039d15f209d011e0c2804100e6400c04f80470012021420081c51c0e337c21f904f209a123c2cf85e923aa1b1c98684fe813f1f4c799407383e2002404f87bd00e6412a04fc08502c101ce9ac8a27209e01be2cf905080130214020800907c601bc04f9049023201cc0c2816d087e11547d78047038a3ccc3e9904b200613dc06080a10e5e1cac69e8097022a09b482840c1801201bc04283e300e606140b6843f023211547d7809f2092011c0e28f33209601043e9900309ee03044d187bd02c3064c88b8160838b2abc0778de882db01bc12f811880e70464037804100e611541ed4073808206e4004806f07c63ebc0428aaf0e4248a408c848f0082071404f9049001201bc825838107c60214557871f2332289c08c848f008212f402d905100120f8c0428aaf0e4248a438f80ef00c6027c8248047011601bc24b807305b63ab421f87dd0142464412883390b7a193c181821d1e86078c80c870502da165c5ac41c5a06612f421f87dd129a094412d904525ca38fa08cc04102321f4c799904d00de00241f18085209607647d7819709e213cc8288491038a161a0ecc19d00aa01cc8768119a09a01bc00483e3010a400c08c841320963ccc27b819726aa3ebc3de9117022a492480c4119a09a027c824800907c6414c08c8055009e016c7d78f33206616fc1d34119a00607c4801904d00120f8c042904b26aa) (ReplayFast.packedGroup 6 0x2541ff870a812b03fc41190b110b9006604b831700322e7a043c087012902662938866810b026c5d480a1177e02645cf8085013d0286050856d15360cbc5b040a181362ea40508b9f010f14a45ea8527010e219a050c2e11391027e3c6914514f1026e19e8b608133148c5df4097a4d202562888ba8810f021c5df91570011021e4d280850f1a29e48a28523173d02162b88bb481033a7c377838880ef334c385407587622212039c70b104615ec18d87da80e30ee425781710e3a0a6a037c991167214c4592406b8cae36444c1827e80c71b2467440478672011a030c61d276d016646692e880af1bfc49140538c3a02da026c4af043e43aa025c00525e1012683d83f51e8d011e2af86510e21010e021840b07ea426a021cf151eb101061e183b90c5500f617883d0807708fc0a08741006a083c8a44019908a394a00ac3ff20e9002600485ea8017487c616864b1be50026330865d1795000601d904d00123f94042904b0906000400c8041030a002c00a915f2092014c91c84dd1346104c51187b920a61b6c8c28a31107e334c9f74015a0963ccc1fa80091fca00f40208185003200ec826904b070a02140cb84a31f5e46140ca8014801712fc020818500163ebc8278001008e03dc02140478076413400c904b26aa1f043948041030a002c7d7800100123f94042922d008703247994041800201040db8009107101060208001036e075c0049370803313c40008009105a3c7a000d04b200613dc825803b209a0e1424190030002011c1f080190e9e10bc333842c803300ec826904b20060004023935507c60e14241801900123f94088806901220214020814f022a4f141709019208e07ac8198049008610b43e3870d03ce39ac82140438076010a023c0091fca00ec8268385090602143dc87bd085e445c216814f022a4f141709019208e010e73588148033400c825803b209a00247f280851e6600f400c804700ae4d5200cc1f1200500060048fe52006044401d904d2096120c042843f0002413c00c9049088e3ebc0268f33111a010c82881bb0b3e03840258be900af1ef43e091170e5202f498a404d80123f94088803b209a120c042804d1286082c0c2901903520f9c27b883f029a1d0a00cd0030002413c21f904b008200647d780571e66103c1fe90510362015c79984f700123f9401d904d090601a404293150eae34f43e0935507e6414c72087312089015e01d904d010a069a00cd0030002413c01d904d2096120c0048fe5010a3abc0808195203206a400c904522be3ccc01e80f500ab0fd427b8077029a1c7a00cc10100b220cc70d4001887e00247f2811100764134825838500d202440428041088a11047d7904900b244cc10590190352015407c904504d209c4821903309ee00040f3801880ab06a4825803b209a015469e82bd05120a3c8228269208501560d480091fca412c04284f72629011e1da8f328087018427c87570f822fa201dc03b1f5e015c026804720a200247f28041209613cc02180b3087e115422c904f209230a49e493508087011c828904b00123f940219019022600ec7d78085030a0154037904880af011c8288043203200ec7d784211e6601cc03a80f5209e411422a805720960fd4035818500c501ae27980091fca021408083c7209213740f28a26808f00ec7d780411d5e4a0c22d845d008e02bc0dd8758808f00247f2803b1f5e4a0c22c904909ba012c22a904f07f210fc02190190226021402080470162061441f874b0eea0eac2de8e31001200ec7d7928308b241240208fe500864064089843f08aa413c02380b1030a021441f804b07f213743a58775074a0dfc04c900a808f00247f28085009a011a021c06b20a2070402181852325010e021904f00763ebc035905109261d7c82480091fca02148b89003022220fc3a1919926b2412a035c03b1f5e0654035803b1f5e1084021904f00ea00247f2894308b241249d284dd14d901ae01d8faf0842010c82780750b2a11fc0c28943087e116482483f900e2128403587d080e3010c827803b1f5e061400480f900e2411203acf3301ee01ca021c04100763ebc22a848f008602cc0118436808700ec0ca8fae807700247f2803b1e6603bc0219019030e121c00584352091010e01d8f33010a412c1fa8aaf0e3e4664210807520a2010c21a831d209213c424589a28087108401d807520a23ccc82583f5092603bc0048fe5209e002c0c2818b031a4d4c88a8095200500ee825803b209210d482783ed010100ee825803b00a6400c27b80091fca13741f382830085014e0048fe5010a01040db8083003e014c0ac90491d564f7a01dd04b00123f9404283e30102125c21a84132092414c26e8043200600ec82884f3144e1ee43de91850ed23f5429a901919a6394201dc59f1a0243d487c92390075010e825838100123f9426e8043010a3ab408884f7010e025c4d180cb03c1025e26e80430f721ef43ad91850ed20e9441f85330aae11340c58596810f29fc88c8a268103412c0048fe5010a413c00580f3030a061c0c5818d2032020480180951e9e41442ca8086812b00247f280850b22021c8288f4300664422043c4f7022211f40d88097109a1f343ec84a7094214dc30486490fb502060da9353220a43d408f817d1d4901ae900806a80eb3ccc0778073a09a)) (q (ReplayFast.packedGroup 6 0x13b205ec6930d8e17fa041c6930d8e035c0f580bf1eba0bd417d850880834514020808326d6312416284cb078e02f42738cd51c2a04440828a4d0239044636386e90476175c83c824700fe4cb417b8502820b03043be40bd8082020c62486c709961bc437581048107312407082c50d8e132c74f80bd1d563ddc96686f10dd60efc7ed86891efe0442020c2c505ba038406082c50d8e132c02086e90cae237c04181fd023e18942dd88111bea12dc9188120823f001402082c50dd2293416f40838106047c2fc412191fa219a08fc0e1018218ba041c0410182195c09f83c70ef90106162812300820b1404191c911bd020e04180e1018201ea08ec4cb1fb61fe2020c68901c2030416286c70996054c08e805d0106046c40887f9079e00dc1008e6904fa040402089548237046c1c69368823b132c08e86eb09cd047608a8df501821b1c265810505d6184a082c1050475046e05f90ef00fd03861628eb7058a038446f8655042e1a246d540e18dd64f5c3498219008a0b1426584e720f2132c070911b017d0386349829881830b1426580c101c20f0c08d86e70d261cfc83c82988237038432a80c1058a237c2e686890575038608d82c51d3e132c66a86c702760c4c33a81c301c1046e06082c50d8e132c37886ef0dd6159c2b484e511be20440888875254a05ec1ce41118b7622dc082c02106f5030670c86ef22a1020e4838105010502f61d78eaa814305bc05f409d8d86404204bc3ad006615ac7b483631379013606a92a6803f132c974801f0a0900ee18b803a803f04842698033003e013475540738ba63be2026cd6f0b920e7201dc03b0cc2028201dc03b146e01346de865d1b7500ee32f82070dfe1b7400286230db21a4416c914f146e21ac04b81d300e61804353868f1d9a158405e803b22b20e641498c0b277615b408880c1194e2c5c5298c33013a3662060c22b0fe642dc0604111995e368458f8a5b013a30f2060c2350df60cec1be82a3152219ec88880c118f6157c55540c19aaa0b242258cda817b1bfc39f914f1aa1025e51b8bbb00e6145c8f1404d809a01ce37f873f146e2e9a026c4d7009a1bfc36e8601146e1314002865f0c46081c28580971be237dc03989fd017a368204bca37012e1bfc36e80050c462f0a04bc6ff146e1b74300804d0cbe081c2628647012e02f42888a1a817b0e8c3d980bc812f28dc28584d700e6144452540738dfe1b7400286230db21a4434581d30ae63e42026c6ff0db21a449394015802a0ffc365899b00e6013404b8f8118020b9c35c89b50c8a26ca04bc0c11336025c0268c0105ce19746ba40c19336025c026801507fe1f6c31f822f077a3b3426782e71492303204bc07318e501364cd849521b21854039804d077a3b3426784cd0292030428e80968183218c768409792963b42039c01507fe025c03980c10a3a1f6c3238dde818316f41ff8da70fb501ce04b90d90c2a049424a899b002a0ffc37080c10a3a13244f38f0f00e627a2060c6e107fe1c2c41187f5018234b419b80f3160503064a586e102960ffc9b580f302222c0c10783391849025e32e85ad0c82052c4cd83ff012e1aa4861820711664dac56140978c820054836404d9ba6147452a40158182047c04b8551009a047408d851d1b1248fc1cc86a90029046e1ff8a1d14261ab407a90748183013408e80f502360474026811f25ce185429885190296216c06085bd0dbe1b2c2fe8a39026e1b147b0411f809a046c08e811f25ce30044bb411f809a047460080970aa2247a04bc11f023a0ffc35486cd10461fd4410804d0a961a840928097239e0b0473e41259b8e1474522411f809a04746008dc50a3a290a026ca250aa20a7408f811b0d9632643b686530099047e6ac83ff1332136c975411d823a14748f1411d823a047c2a9865d1b91047e08e865d1609047658185531b8d046e192922b05b6046c08e851d1b86154476581c8823b0b6c52085511d96285a08dc6cb0a9a222208cc21705ad04568ce84e082271bdc02282b68223158483f9060821f19343fa855b0746170441a40ff841e09fa07cc2170ce903de8ce813f047e057207ac399247d03ce8528ff5247e04fc167814681e3183c04f404d87760132077c65d013d034e18985b2813f02845b88019013e2d2a050c0a117aa49a40698ba88033034c00c8ba881db057c2d88610803302845ea86c106260b1400c8bbf116a1b6433a86e70dde49bc0708b9f0a462692070c4cb221a1352069c019177e145c4d240a19a96006600c80a0819f42342aa40578dfa015a065cef104ed03261f18314818315a409e40bd8ab6137a05bc02b0569021e19a8086816716e463840b1805a1492051c1bf1dd1025e32084d8812b134428240878c96098a042c05f13ed006600c8bfb012a269200cc01916e2025c0428b9f134a021c5a580a306f22f52051c9d9010b025c00c8b71134a02148ee8b4a812f025c050cb4b00322dc404fc0851349025e1898bd5012e276204dc20f1ef5025e1898efb1a222f5200cc1d3134a29e438088b5012a00640958317042200145e691270cbe1b643008623040e1a3c04b8bc7173e16ac01d9159166e14546ba8b8f0b86157c0c8409597aa303c5ea905f17aa02545e3802900ee208c3fa8cd30d522f448e79075040e0e641e38df50ace312440c409597aa) (q (ReplayFast.packedGroup 6 0x3e04880970116001c00780548147001c04b808b0122023c7dc80e913b6039c12a40978156001c4b8808b011e390c04b928d06aa028c46486c10791025e003800f012d02ae8508e910222003c003808d011602ac7d4400f8376001c45291070122022c72789db06ae3ba447780310d3e162c0458091011e3ee4074876f001e22aa055c6f91f41025e045808f1f761be47da40558df23f62007ce5504663ec2003c055015e001c0078919121202340478eb90f321e743d088430be6025c73a894f228a24e42918864812f02bc003405592c219744b2400f811a0244045808f089e1f2491e865d001b240c75c8916800f24ac32e892880070234048808f0006001c75d800d04de003c0ca9020801f001c37e93d30aca0152006c6fd000e4f4c2b2800d0f161bf402a400d801a0244045800f1fb23f442798097253a3ec204bc09101163f4405d80c70186031472a80e2801f022c048800d000e3aec1358fc10b3e3f5c33b809e801b001c37e93d3001e023404581111f4a4a747cd800d26f64e847d1400d8dfa001c9e9856500190156941800da4ea169a003c0910116023c74080071c8604447274007a4b23a02001c08b011e000c740925b24b2390a001c6fd030a3aec001805501ee03ec003845d120e11ac0558941012d001e0c2808b000e3efc00640fba636093416382dc801b1e2c87e800c81ef3aec00188670cb2143c07b86fd00a603ec7df8ebd107903ee0c2811d01f6065404b411d8122022c0038fcf09ba185a07bc11d0795015607a80030aca015407b925f023e0654048808b000e07441748f0d02ce212208fc6fd05a103de07a805501ee000c9378ebb0aca022c08f81a5000e394404581211f2a058c424412189ba2272006c0bb001a022c0478f070e8a3eda08fc18501760034046808f01f6065404b8f211fba407c3a28f24812f02ec006808d0122047a02ad15700063aec0c280bb001a023404884af138a4d840e88055012e065422e8363023f3cac7ef87452061025e237809722110156048808b08ae11ac1748fd7000e3c347e0867702ce46e2001cebb00aa000c0ce84570326276a08ec6fd0b9e17549bb82e3279e1b5a02ac0551f7e06740c9808d01163e8c781840110cd015693f8003095e105a001c6fd22a249fc1ee81930176000c06380c3011a022c78185e91f16059402a8fa4823722f435a92f6822343440c140f5807622e2015c02b00660d7418140e1865e2d5204ac11101ea02d4684811b01ea02d403b88230fea334c08880e10c9e09442de86a1078e081c8f385c7073200149b88311058a4e0408e809503f504765488aed269a2c4208dc0f50222038408d800518921ae208dc0f5016a342408840f58222193c365811b023a334c03b88230fea04fc978820701e9047608d811104a21b2c18c914a823700a432786a919a609442f3832101c2299c0148077104242dc0708a7114ca164c8d440f581ea171a088c11b016a0e84088411b8296044419a87d48223334c16d81058c9e1f6a070c1850052193c070833919a6081c3ed855926d62dac03b882b0f5a243c04f40e1830a00a466983390c9e0f042ac870b10461fd48e78bbc81971a7c4bc84e681830d3c63240499146010426592428087010418c804301060104097815106aa314483d804907da4f8483e40438086141c0418eab271601040218157036e141a021c1bb0106228c89084cb09d23aac3788901018201042c5835b0196462c09781511e02314431581eb0085032e02080831d564e2c69d40c187ba228c8a281da810721ac070820f228a03041d78083099633248558e9f0de2032c3ef91210b11032e070820f01820ebc66483bd0106132c81b88b70d7e3a7c37890ab01964514313810504f61072082c9cf049d038602089c3119a451462484cb078e4ba435f877c8197451406083af18920104265840d0202179407083c705ae23344e192e901961afc18c8bcf23a2075482a40e1818217948a28101081a3124020820f01c2228c74f82d901020c640828377234d04167c1824e81c3083c060886b119d030670c80e11d56030416a816f0fce042c20b40e181820104832826101c200ec20d91770c4d03860208eab1c321bbc06080e104c241946fa8c4907d628b4313841e81c30b5439f40c19c321bbc02084cb01c20414088873f119a4ae40ab80c082230104690810581c201048328eab00760acc1f48627101a106a070ce190de2209c6248eab04fe250c4a3841681830c6435f85048107010434584cb0d2e1a4c2ed8d6e8083132c36382c501c201040418c49012a0ebc06086931ade10ec03f81110d8e205c2f7805f0d8e0412088c05f0d8e462c082c15321e6046a060c041058a038404180950d8e132c88687372316054c4358ee6812b1b1c2658df51c323aac375805b221a030445b84ff012a44848698837082d0306265918b0fbe3b940a9815503ed020e041804101c2030416286c70996041405e8736820b0454041804101c2030416286c70996001405e87371bea076a05ec0110c5601442f64083810615a42b0818881070b1404184cb017a13b443582de817b020c02084cb01c247c400282c51dca0f3c32b90e7017a1a1416f40bd8182228c38140838082038406084cb0dd6014405f80bd01060b5427640bd8082132c3758051017e02f416a82f5275a) (ReplayFast.packedGroup 6 0x8cc016803503fe00f4271869f086a01fa01fc011004e0bf402e8313058a036c0748229275a1f8c4088cc90ed9009e2ce801b80220c4c91982d500361a3c34586c50932009c3eb8005055e435c7298ffa804f1754008831300361b1424c868b246600143eb802721ae1efc25b4027800a38843eb401b80220c4c91982c50036126401f85cd004e0bd4037803f000a009c78492330022006c189849900f625443b64027800a48cc008801b0626126401f807b0426173402f82d5058a0c3c89680db01d24eb434f80271c3e049c3eb845f08c606941cf407b8426173402f82c5076e01ec187912d01b603a4763836e80f7084c18982c51e120bd4763806f801a1a7a01fc2c50036004418980bd1df2017c16a803f00db23fc26580150ef900fe16280bd1df2017c40883cf0ace018404d401b80be00441899233058a00fc00d807b17c5006e01f801100be0b54162806100de083c00d806d071a0e72037c05f0626087431780b280db004401f806100be0b54162820f00da4e2c773892f00fe0bd42ff406d858a006c50f406180be00140168e09043a195c342403f8b9a174c2fa4011a4660b1400280bf00221b148f28309045a3c2416b803f00da0184177849a80db08b43629233017e0b1401f8061093603b43b64061858a35940154011a4660b14002806106120c1436093cf00be126489681f307ee036c06a80e9002207bc02a8033200a0e7a030c0610c5a0b140364061858a0184036c6c10616205c33a4061858a0b5c162805f24660fdc0028f0912ba0bb40088061042601540199005105d018600284c323ba20ba008d23302320044201405585e212ea029ccd30c15005e00b806e807b00c4010803d2495012631c85310c3d011632a80450551006e0918ec6801f45dc0ad800f27b22394443895f125a08f47ce400f803604e400784cd1da209043be401b877a01b410d821300361bc49a3877c801f04e41de81411d16003c7688878801f1df41de80cf072d003634586930bda0ffc2fb877c800f0e6408a40038092000c007835f025e0034001800f06be04bc046808f00ee208c3cb80068093000c007835f025e01244b4807710461e0404b82e711b9012632e8003001e0d7c097807710461e5c044400f8006003c02486cd07fe000a024c6a90005003e44a88231006003c4b589090006208c02487810116023c173936b040e238419882650c8a25ba024c00305ce1e5c4848053009222f2029c08d011e0cc419582c311e90126046808f0659003e32e88ae801b01dc4028e70800703d444a8003001a015419b808d0116003c45e8c310f4a1d8c0c7855311a5003e006800311720c4c007837911ad003e006800300aa02340478e890ec248f475c88c28007015419b808d0116000c0c785531141000e3b387ab0006222c61880548007015419b800d1172000c07a808d0116023c360809f054a021c15b856f0f520d9419d8313058a409c0de8308801b003c45c80f5011a024402a800d1226254c2a98049172e014c3b287610f2244dc2a485450a8e3c744a2856d0d021a1c35f80410a0623c40a28ea280a7003c006805512a6154c07a8e73122501264a980f512260cdc04680910116131c296400d80aa003440487b50092202c3ce80f50cba0222006c8b90dfa003402486670146014c4554049811a02444ac85531cda15242a28933129215b4024400da26e003403080a38cba25aa030c0f5122e25644b483370aa6099c4b7400d8fd21e7407a808d011e003445c866700c10156001887f0cba220a007c00301ea0234048800f10e221ec74980550fca21b43d188b9000603e443e8e7110fd003e07a808d0122003c19b89111d261f943d18917117203d47388667122a018603088aa801f156407a808d0122022c00789110fc23a4a007c55911720234048808f1d121d843b391370f563a4c00780f912ae3a844ac400f801e0d9a044c08d011e242475c8918800f3ae44814003917203d4001800680ab0d0c04680911d2615f4820400f868623b2003c0070626001c007808d0122022c7e480bb2051001e00780070122022c047835500aa022446188e7068641a47e68909054a41bc14b929a8113001c007805506aa0234048808b068240bc0ca8fcc80ab023404888c511ee244c4748331238e1e6c3da8e931221003e003808d001e15b402a8089118a23dc4748331238e4a046aa408980aa003c2b68007011a022c047808911223ae497b87990d6a15bc04388f481130234047811b1185015602a800f1e9e1b047408089011a022c937813506260b1433a8f9f12763b445f54055801e3d3c046808f00aa028c189901a814723dc046808f06aa23a41a4901c80ab003c7a788910ada023404792f706821ac435a86b3203a0d540e383590542406c80b82f719823fe2007c007011a023c00788c511863ae43cb87a5260d003e00789090cba240a007c00f011a023c19883290f2e1e9402a40978116023c4b78087122d01561b389190cba245a007c055001e02ac04b80a30177066493740978156025c05140ab86864ada051c8e90682239a04bc08b011e0c4c7d940558222003e003800f04960934074909e801f0234047902512e2001c1ea90230b2a0234045808f12262d6446b8eb90f3215bc0438964800f028c003809713b6022c048808f1f72003c7e6895d10b1)))) (q (q (ReplayFast.packedGroup 6 0x208c0348087025215745aa808980ee20ac3d6834106d20062043c029124a01dc41180210b7a1a8403ecc350ea501a603b882316d215740348bdd1c1a2fda034ccd300420412033d34100a10086010820317c1008635480f1000a1b8436688230fea03cc2f3401785ce2cca009c0170dd2008413f8363002e1ba40108279253a09fc0548d9104a21bdc05f868300ce0a141af8371041601fc3198733250648ec8d68479002500863748017014a01a4780802122d101a61b182ac802f05bc05f835f06e218c403f83770e1201a412886f7050e48ec03e92750e664a0c3878479041219dc00b407d8dd602bc46490d100f70b547b44079806a02c2039c13f247e22cc966815d131240dc6bb40718d46382a037c20f0ef101b641e841710cd013e0ad8004809301240b9803b027e013c4e281da809f01240b9813f0076159c624858525a21bf4257874c8093013c024806d0296312445f8f8080db01b4024c0490dda195c0b840498ace0ee499b8ecd0d3a1a542d7804f087a05fc024406d989228a2035c03d01a5013e02784af00da076c0ad806d00d6013c25783b90ace04fc2bf90a509da1c0c18186951972119c7b4406d80d6013c25484b118924dc40a0936b062222fc10e9381005a0304741406b809e12bc1dc85670cae4cdc08a81db26d6083c830404f809e195c48d83630772105a031c2c505224dac18881ef23c9013e027804918922672027c3b902e645642668063009e0d8c878913f08dd018e0b483b91892107c31080d280c31a64122405f8c8e1aea02ec6c10dad015629191e280a70d141b54025801a0092028c09f0cba2eca025c3c7040e473c6c5404980e205ca022c773044100fe4bd8aea801f003c006403da556003201bc1d3015e195c25780d11cca1b243fb4005800a0034097401d8ac6007425780928057154c3a9402783d224c2001c0030f75005e0018c2a8027000c8b74011826a0392006c86700220c4c0029139004e0044189800d107a201c01b801700563d7c0068013004e06ba015c04b05aa46ec00286ed0de204340158f3e802f0034403883d004e00441898005002e0b548dd86ed0de2043472b802b8c5e052472c8638802f004400b800d06260fd40154017801a201c013801300220c4c2b180170c5e17442e588bf007d00de0068807004e004c008831307ce00dc3c2804b007a158c31785d10b9600fe99b86110ed900f6008800d06260f9c01b802b900e20f4002862f00c605ac024802a806f201c41e800505aa005c8dd862f00c619540a486390057395c7a04027801a01e4219401380220c4c006801305aa10c47558c1a802700341628027002620f2013c011062600340838807096e005e0d1862e802300341a680511c29003600882c52466003436280170b62009c18982fb1f8a00dc2e98edd1022052401590b309c627fc06e88bb1c960ac415c402b802e003436280112466009c17d85a11f89009e2d886c5058a02fc76e87ef058a204427189ff10d6313a00bc00d0d8a48cc00882c5000a005c013802b017e3a7402e8117094a138c34f807d0ff100ae0158016806f1a4c2ff4027804e00ae189862e804f017c3629233058a02fc4088073005647fc0308036802f003487b9233002225d420182fb0bf100360068629002e0c4c36d85b2802f0b1400b82dd058a00343149233019217b4008802705fe204400b805f1df201841e785670136017c3149233019217b403640278fde005e0068629019248cc2018011001a18a491980c90bda0b1400282ff05aa204425291f5027e138c27287d708c232e40808703095612cc065819b040203fc00b400da4660044013803d007e003416a8044801b48cc0138011007a014c00687d680a71734022c1490ef90036013803f058a0b749198011007a0bec006923510ae175486b403fa466009c008803d00a6100a01ec31308520fdc42b811724dd009e31685d30ce9006e95a82dc80230044189803d0c5a00f400d801106260b1400286c5004e4bc401f91db045a17c402e82c5000a18bc5268993008a44947f180de807f0c4c36282f50c5e16c42ff4027800a0adc0138011003600f401f8135058a39ec02e86c5062648cc02a8811094a052445d91ff1c9501561628695030201548ed403f80ba1b141899233000a00fc0358841225e050c0a485b1224a18e4089406b80ba1b14162813909c601541878f0903021fe202ac6c5058a08b439e85f11e0a4ebc34f403f800a0ada01ec01b24660b1401e86c5016600fc2f6881105ba001402e8ae51cf63cb4664403f807a02cc00d8011062648cc162800510d600fc9db92f100ba015442087d70272138c0808f130ff10156189800525e201749db80b30d8a0b1473d80b70a762f8c1e58f05265601fc8d9806a807f334c01e86c5003600441899233000a009c4ba82b70c7247342d886f70ca6268201ec01b00220c4c91982c5000a1f5c01e82f9007e1db46808506807f01548c1803e80ab39ec0028f0905ba017409c8e8b07221a4c037403f9cf6040491984351ad61a7c23682dc807b48cc3eb801b00220c4c1628027007e0c3c14f868b0d1a021c0168031006a00f403d8e7b01aa03a402a806e810f1db473d886b13020f1c302407b805a00d401e82051cf601bc994824a80df00148fa84611c4100fe01392330fae004416282fd007e) (ReplayFast.packedGroup 6 0x400a85c500720334376868504b2034a01dc00f0072000400682c50d8200ec020839b01b1010600080390b6d00ee007803d000100e60078001001a000c0b4806a8023003c0008019005a198401e8bba80030044000802d177600e48f180030a462e6a01cc02d002200048f18ba70a2e2eea008c00f255200441e2907b078a00447df80291e8d000601c85e1046e00040089167269500e601b802d207d0046007803b002100568a7800e8023003c59e803d001e2cf4162833b0d820c24183800f002200b406981550cea07cc896932324de03a402d858b00290046007800d058a1b04155839b0c4605a402e86ed10de49bc008896c806700dc59e402d805a00dc0198b3c805b00b401bc03b001d00b60198355005a00ce5fd800e805b003c0168f2923c600cc16c8387006d00ce00791e31e524de4019403782de0732019d27f17f100b600786fd0c35007e01c858f06962f64096806480370b5413f4013a14e00a47b54007801e00ec0ed40058d26188435e870900561c3c21a807f236217fa001c00f00061afc2ed86bf0006020400f8e9f0dd63aac00286bf0006132c04192b500b1001635f800302d2001400f8080800b1afc2ed8003800a000c0b4800c8007000c002c4cb00821b1c162801b001a050409c8033005a0124002800700261f7c497928305323852009c667002500ce47f82d5014100b609d88ff0ce9006e363804109960b1474f8eab0dd6006a007c00f013d00ae1f6886680530fd44334027880a219a011c49f10cd00861f38866803b101c43340178a3e219a00ac8d10d2a0182007c65d0009000e001800e8027000c5e74007800622ea002cbd30007000c29791e28007001c001809f0cba2ef2001c12f000a000c04f81490426086c17386a100ee208c009889716462d3c280864b06622da43a9855b16ce42345b7865b16d9004e03b882b0f5a001404f866100263ffc00a4013802e42445ae4003813e000c5e24007800a000c04f800717720b9c3548b2f0c96004c00e8a7105160ce41ff8320803b001c0018bb9009e35e2009c0491af1001e8f18003000e0b9c5d2800305ce00148f18083199d001e00a83ff000a027c8f18003000e2cc435b870b104620940098a731df6333a009c0030d420ce4023905d171601245cc4007800a004c0e980068027423400440078d5200143cf91e3181a3ef419085291d2d000e01180210c9a052c669807710461fd400e8007078e081c8e78013004e133434e8003005222049b6890480530c441ae4007800e081c01440078042052c03b80130006208c3fa8cd30c9a001c2e34029804e38ac0094027829600843268013003a334c03b88230fea009c0028029078e081c2e3839907c900a62b490a521464772013c0131a1200843268cd300ee208c3fa801d07ae081c8e785c30b523b4c6698027163a4db467e4027858a0c4436280a10d3d00860098023016a3424010860f004602d403b88230fea00741e38207239e009c5778e0d19b9009e01180b5003a0084307807710461fd40254023803a004c2de86cb0006010c00a402181e21c2c41187f5003a004c0018da311aa473c1cc8207022a0f1a009c14b0406004c00e8b868027008400e8023058a000c146805f00ee208c3fa8cd3004e074c009936b172e081c10791cf0b8616a449a87730665009e0708b68804701dc41286a119a20142010c01d00be01dc41187f519a61a841e38207239e008457a8752804300741e38cd300ee208c3fa8207239e1b8c013401d8296008400280490d96000c669801d005a008c4e8937100ee208c3fa8803058a0eb4015882500a200a453b4023875a00cc02486570ad602bc1138d25014e20dc03d8395004600d416280bf008900b601a8049058a195c16e89d1015e3c02015c6410b5a473c10382dd0c762742014c553005214a45ce402993f201c452e4021800a000c02486cb02960074014802b015a0084001402b8006001402486cb02960074014806f0cae3c0400182150043008400a402984ba00dc18882c5051a02bc0148e691b2244ac0bc8d6b21424c72014c0af0ad60b5429c903f2336232200ec0050092000c03b88230fea334c32b85bd0d12007410391cf12c5009e6718af91c1a36fa010cfdb02860afa001c003016a01dc41187f519a6008401491ce804300ac0108003016a01dc41187f519a60b842de86cb26d64dc41488311040e4e0410e893d1d1e00040fc802720ce189c36280631b9e0d448948e448057008400180b500ee208c3fa8cd30052473c61f4029840e4daa010c095000602d403b8821216e16f4002936b05220084181821d06760d441a7802d096a3a6c188870103a635846ce40218e024dac18882c506fa4e04181830525ca1dda001c14b00ee20ac3d688290e3200ac04a8591005210fc00283e301e2019c0108089013e42bc15286650cc60a9c25080530f9a223c001406781de2dba015c02b164500fe92a8c2e8057008459080f10f4d00a6014814b005601dc41587ad104603c4162803f16d2043c5b3403f81e2027c01f890f164d00fe0878b2918ba0da2015c5bd233a01ca014c029004200140348049007e389c03b88230d4200ac028403f800a01a402485bd00ce193401f40678d4200840148077104a01a4002804900ce29aa034c06914ce01a4530802901122992034c02900ee)) (q (ReplayFast.packedGroup 5 0x229c2d3853f00ee03ac3ca803d003e4724124804f00b6391c237808513fe0044020800f003a3cf2006c001005e000c02780530026126c00c842700be00ec9e9808500963efc02d8425078a03ec019854f1f560032009c003009e3efc036800b8006013c39c805b0016006424440118102026400b400b8006013c01240058002013c002870700421c22001c0010006016c030805d0dda001c03d800b033a006a005c01900b6018402e8087000601e411885f880070064005805b00c20174003813f00b6018402e800b0062000c03290fb00a2001c377807309d200dc03f8049120e206c009400b8016004402a80588023016c030801100ba001c034802300320b6c0138b29168200541918830804f016c030801100ba001c00c82db1bfe016c030805d00d2008c0138c350d4a4c8440940278d4a00a41b6807d0f49008e00086ef0dce1bb402d80670b6200d403a8ed105aa00ac238400b80b6018402e80870212006401882db172e1a940138043004600fc02d806100ba002c418403f985e00fc1a190cf0cde41ca021c335165d009e02d806100ba011a011cca517b6192c61b401780b200a459440118032016c030805d0dce005c02680110bf1005e00c805b00c2012c02e80310046005c839802720e1008e020809f0046020a01bc07309d2497c0ca807e806b011463f4029854a027a009c029002615e40384031a2ca010a015c127227900a6014801d00563d52014cf570052425a00bc057002e018a00fc10302162554012801f006209cc00c8426803f035c085810300da00e49ed85cf249603f401a8e472201004e009801d00563d9a007c037003d001601b8005001d00fe01b803e810f00dc81f4083806e495202bc057001d020601b861e80ff003c01b80b880f700dc2ef40778ae6003a039c4eb001d01c601b833e80df00dc7b9406b806e0e7a034c0372645019e9c2800e80cb00dc3bf4063806e163a030c6d5001d017e369800e80bb1bf4007405b8d7a003a02cc03716d1014e30e800e809f1884007404b806e0ada023c03716d50116311800e805b00dc0164043806e38b2020c03723c600641aa8b3d0082403400c81ed0bd23d5c0b38fee8083058c0b28fef24fe3d5a01ecd3b1dee01b201dc46b034100e60018025804a0002017c00f0002000c02482e2805b0e7c93e4019801e0c4c00040159652193c5cc4011801e08dc0ba869920ed00364df865d138100060078001001a005436d862123c6004401c80190a460fea00ac00f00020b1401d86750fde016c09d8135002a0034360802d01ca00bc1558621227605bc6b682251dce4a4420c403b801e000401e803b001e) (q (ReplayFast.packedGroup 1 0xe4000800b0006013c7df8053079601b2000c003009e3efc0028001005e002c001804f1f7e014c02f800d003200941e2800700de00b4035809d0ac6) (ReplayFast.packedGroup 0 0x48003009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35129 : (runProg 6 (evenMask 217) (s35129,get4 s35129 0) p35129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h63 h64 h76 h80 h84 h90 h93 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3801,(R Z7208 u99 99),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R Z4839 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1833 44),(R Z5254 u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2666,(R Z5864 u117 117),Z2666,Z2666⟩⟩,⟨⟨(R Z189 u76 76),(R Z4108 u117 117),(R Z7739 u28 28),(R Z189 u76 76)⟩,⟨Z1129,Z4924,Z1129,Z1129⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5465 u109 109),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u57 Z2940 57),Z6244,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4405 u93 93) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,Z5022,Z1379,Z1379⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R (R Z5581 u93 93) u117 117) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3306 126),Z6713,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4740 u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1663 1),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,(R Z5714 u120 120),Z2432,Z2432⟩,⟨Z3528,(R Z6894 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3858,Z7337,(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z4857 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z5278,Z1871,Z1871⟩,⟨Z2700,Z5980,Z2700,Z2700⟩⟩,⟨⟨Z269,(R (R (R Z4159 u20 20) u84 84) u109 109),(R Z7801 u99 99),Z269⟩,⟨(R u71 Z1172 71),Z4956,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z5489,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6376 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4486,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1461,Z1461⟩,⟨(R u44 Z2254 44),Z5612,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3352,Z6759,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1726,(R (R Z5155 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u80 Z2490 80),(R Z5744 u120 120),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3613,Z6923,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R Z7547 u99 99),(R u1 Z39 1)⟩,⟨Z1046,(R (R Z4876 u76 76) u109 109),Z1046,Z1046⟩,⟨Z1925,(R Z5418 u93 93),Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z6052,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4197 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R (R Z4975 u93 93) u117 117),Z1235,Z1235⟩,⟨(R Z2082 u120 120),(R (R Z5517 u93 93) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3048 121),Z6460,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4592 u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1557 63),(R (R Z5092 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2316 u61 61),(R Z5655 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,(R Z6832 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4781 u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R (R Z5176 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2581,(R Z5786 u120 120),Z2581,Z2581⟩,⟨Z3651,Z6986,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R Z4024 u76 76),Z7641,Z88⟩,⟨Z1089,(R (R Z4904 u20 20) u84 84),Z1089,Z1089⟩,⟨Z1962,Z5441,Z1962,Z1962⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6148,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4243 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z4999 u120 120),Z1341,Z1341⟩,⟨Z2169,(R (R Z5543 u93 93) u109 109),Z2169,Z2169⟩,⟨(R u62 Z3192 62),(R Z6549 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z548,(R Z4659 u117 117),Z548,Z548⟩,⟨Z1608,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z1608,Z1608⟩,⟨(R u126 Z2386 126),(R Z5682 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z6861,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4816 u76 76) u93 93),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1791,(R Z5225 u93 93),Z1791,Z1791⟩,⟨Z2613,(R Z5814 u120 120),Z2613,Z2613⟩,⟨Z3733,Z7083,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R (R Z7250 u28 28) u99 99),(R u1 Z7 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4843 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1837,Z5261,Z1837,Z1837⟩,⟨Z2671,Z5886,Z2671,Z2671⟩⟩,⟨⟨Z194,(R (R Z4124 u20 20) u84 84),(R Z7746 u28 28),Z194⟩,⟨(R u55 (R u7 Z1139 7) 55),Z4928,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u7 Z1995 7),Z5471,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6256 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4411 u93 93) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1390,(R (R Z5032 u109 109) u117 117),Z1390,Z1390⟩,⟨(R Z2241 u99 99),(R Z5590 u109 109),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩,⟨⟨Z659,(R Z4744 u76 76),Z659,Z659⟩,⟨(R u1 Z1677 1),(R (R Z5141 u20 20) u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5721 u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3547,Z6899,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7356 u28 28),(R u65 Z27 65)⟩,⟨Z954,(R Z4862 u76 76),Z954,Z954⟩,⟨Z1888,Z5283,Z1888,Z1888⟩,⟨(R (R Z2715 u84 84) u120 120),Z5996,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4170 u20 20) u84 84),(R Z7825 u99 99),Z290⟩,⟨(R Z1203 u20 20),Z4960,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2057,(R Z5495 u117 117),Z2057,Z2057⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6404,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z436,(R Z4539 u117 117),Z436,Z436⟩,⟨(R Z1471 u61 61),(R (R Z5063 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u44 Z2258 44),Z5618,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3359,(R Z6772 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R Z4769 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1736,Z1736⟩,⟨Z2507,Z5755,Z2507,Z2507⟩,⟨Z3617,Z6929,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7589 u28 28),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R Z4883 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,(R (R Z5423 u93 93) u109 109),Z1937,Z1937⟩,⟨(R u62 Z2786 62),Z6068,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4212,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4980,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2095 57),(R Z5522 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),Z6476,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z503,(R Z4607 u117 117),Z503,Z503⟩,⟨(R u63 Z1566 63),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2321 u61 61),(R Z5664 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,(R Z6840 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z787 80),(R Z4801 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1758,(R (R Z5181 u20 20) u84 84),Z1758,Z1758⟩,⟨Z2589,(R (R Z5793 u109 109) u120 120),Z2589,Z2589⟩,⟨Z3671,(R Z6995 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4052 u20 20) u84 84),Z7654,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R (R Z4909 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1968,(R Z5446 u109 109),Z1968,Z1968⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6180,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4319,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R Z5004 u109 109),Z1361,Z1361⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5551 u93 93) u109 109),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 Z3197 126),(R Z6576 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,(R Z4679 u117 117),Z599,Z599⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5117 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u126 Z2393 126),Z5693,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,(R Z6867 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R (R Z5232 u93 93) u120 120),Z1821,Z1821⟩,⟨(R u55 Z2626 55),(R (R Z5828 u109 109) u117 117),(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3741,(R Z7108 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R Z7273 u99 99),(R u1 Z14 1)⟩,⟨Z897,(R Z4849 u76 76),Z897,Z897⟩,⟨Z1860,Z5266,Z1860,Z1860⟩,⟨Z2678,Z5918,Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7754 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z4932,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z5476,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4439 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1421 90),Z5037,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 Z2246 44),(R Z5595 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3323,Z6739,Z3323,Z3323⟩⟩,⟨⟨(R Z678 u16 16),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u65 Z1695 65),(R (R Z5146 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z5732,Z2454,Z2454⟩,⟨Z3575,Z6906,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7371,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z4866 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z5296,Z1897,Z1897⟩,⟨(R u55 Z2722 55),Z6012,(R u55 Z2722 55),(R u55 Z2722 55)⟩⟩,⟨⟨Z294,(R (R (R Z4176 u20 20) u84 84) u117 117),Z294,Z294⟩,⟨Z1210,(R Z4967 u93 93),Z1210,Z1210⟩,⟨Z2069,Z5501,Z2069,Z2069⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6416,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z462,Z4564,Z462,Z462⟩,⟨(R u62 Z1509 62),(R (R Z5067 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u44 Z2262 44),Z5623,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3376,(R Z6799 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R Z4773 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R (R Z5764 u109 109) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z6965,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4002 u76 76),(R Z7594 u28 28),(R u65 Z64 65)⟩,⟨Z1076,(R Z4887 u76 76),Z1076,Z1076⟩,⟨Z1950,(R Z5429 u93 93),Z1950,Z1950⟩,⟨(R u62 Z2792 62),Z6084,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4220,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1317 90),Z4985,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2123 121),(R Z5527 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3106,Z6504,Z3106,Z3106⟩⟩,⟨⟨Z519,Z4614,Z519,Z519⟩,⟨Z1585,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1585,Z1585⟩,⟨(R u62 Z2356 62),Z5670,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,(R Z6846 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4805 u76 76) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1762,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1762,Z1762⟩,⟨Z2599,Z5800,Z2599,Z2599⟩,⟨Z3691,(R Z7016 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z4071,Z7700,Z141⟩,⟨Z1114,(R (R Z4914 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1973,(R Z5451 u120 120),Z1973,Z1973⟩,⟨(R u55 Z2882 55),(R Z6196 u28 28),(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨(R u7 Z337 7),Z4343,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z5009 u120 120),Z1369,Z1369⟩,⟨Z2189,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2189,Z2189⟩,⟨(R u126 Z3207 126),(R Z6604 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,(R (R Z4712 u117 117) u120 120),Z609,Z609⟩,⟨(R u80 Z1638 80),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u63 Z2404 63),(R Z5699 u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z830 1),(R Z4828 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1825,Z5238,Z1825,Z1825⟩,⟨Z2643,(R Z5844 u120 120),Z2643,Z2643⟩,⟨Z3763,(R Z7145 u99 99),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨Z909,(R Z4853 u76 76),Z909,Z909⟩,⟨(R Z1867 u99 99),(R Z5273 u117 117),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2690 u20 20),Z5960,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4142 u20 20) u84 84),(R Z7779 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4952 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R Z5483 u109 109),Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6356,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4459 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5043 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u44 Z2250 44),(R Z5604 u117 117),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3335,Z6745,Z3335,Z3335⟩⟩,⟨⟨Z683,(R (R (R Z4758 u20 20) u76 76) u84 84),Z683,Z683⟩,⟨Z1712,(R (R Z5151 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2482,Z5738,Z2482,Z2482⟩,⟨Z3594,Z6915,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z7510,Z35⟩,⟨Z969,(R Z4871 u76 76),Z969,Z969⟩,⟨(R (R Z1921 u109 109) u117 117),Z5301,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u55 Z2735 55),Z6032,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨Z298,(R (R Z4183 u20 20) u84 84),Z298,Z298⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4971 u93 93) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2078,(R (R Z5513 u93 93) u109 109),Z2078,Z2078⟩,⟨(R u57 Z3033 57),Z6432,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4579 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1520 62),(R (R Z5071 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2299,(R Z5643 u117 117),Z2299,Z2299⟩,⟨Z3384,Z6818,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4777 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1749,(R (R Z5172 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z5772,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z6976,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4014 u76 76),(R Z7615 u99 99),(R u65 Z68 65)⟩,⟨Z1080,(R (R Z4894 u76 76) u117 117),Z1080,Z1080⟩,⟨Z1957,(R Z5435 u109 109),Z1957,Z1957⟩,⟨(R (R Z2821 u117 117) u120 120),Z6124,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4228,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4992,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 Z2138 44),(R (R Z5534 u93 93) u109 109),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6524,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4635 u109 109) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2364 62),(R Z5676 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,Z6854,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4810 u76 76) u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1787,Z5209,Z1787,Z1787⟩,⟨(R Z2608 u122 122),(R Z5807 u117 117),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3725,Z7024,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4088,(R Z7715 u99 99),(R Z164 u20 20)⟩,⟨(R Z1124 u94 94),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,Z5458,Z1977,Z1977⟩,⟨Z2897,Z6216,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),(R Z4380 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1374,(R Z5017 u117 117),Z1374,Z1374⟩,⟨Z2207,(R Z5570 u93 93),Z2207,Z2207⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z6644 u99 99),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨Z625,(R Z4736 u76 76),Z625,Z625⟩,⟨(R u80 Z1651 80),(R (R Z5129 u20 20) u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u63 Z2413 63),Z5708,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3517,Z6890,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4834 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1829 44),Z5247,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2662 u99 99) u119 119),Z5855,(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,⟨Z3782,Z7176,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R Z7217 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4840 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R Z5255 u120 120),Z1834,Z1834⟩,⟨Z2667,(R Z5866 u120 120),Z2667,Z2667⟩⟩,⟨⟨(R Z190 u84 84),(R Z4111 u120 120),(R (R Z7741 u28 28) u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),Z4925,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6245,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4407 u93 93) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1384,(R Z5025 u117 117),Z1384,Z1384⟩,⟨(R Z2238 u108 108),Z5587,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6715,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4741 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,Z5715,Z2434,Z2434⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,Z7338,(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z4859 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1876,Z5279,Z1876,Z1876⟩,⟨Z2706,Z5984,Z2706,Z2706⟩⟩,⟨⟨Z270,(R (R (R Z4160 u20 20) u84 84) u109 109),Z7810,Z270⟩,⟨Z1182,Z4957,Z1182,Z1182⟩,⟨Z2053,(R Z5490 u117 117),Z2053,Z2053⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6380,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4500 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5060 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u44 Z2255 44),(R Z5613 u117 117),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3353,Z6761,Z3353,Z3353⟩⟩,⟨⟨Z696,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z696,Z696⟩,⟨Z1729,(R (R Z5158 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u80 Z2495 80),(R (R Z5747 u117 117) u120 120),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3614,Z6924,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7568 u28 28),(R u1 Z40 1)⟩,⟨Z1047,(R (R Z4877 u76 76) u109 109),Z1047,Z1047⟩,⟨Z1927,(R Z5419 u93 93),Z1927,Z1927⟩,⟨(R u62 Z2780 62),Z6056,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4199 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R (R Z4976 u93 93) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R (R Z5518 u93 93) u120 120),Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z6464,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4594,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1560 63),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2318 u61 61),Z5656,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3412,Z6834,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),(R Z4782 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,(R (R Z5178 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2582,(R Z5789 u109 109),Z2582,Z2582⟩,⟨Z3661,Z6990,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4036 u76 76) u117 117),(R Z7643 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1100,(R (R Z4906 u20 20) u84 84),Z1100,Z1100⟩,⟨Z1963,Z5443,Z1963,Z1963⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6152,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4244 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1352,Z5000,Z1352,Z1352⟩,⟨Z2171,(R (R Z5547 u93 93) u117 117),Z2171,Z2171⟩,⟨(R u62 Z3193 62),(R Z6552 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4660 u117 117),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u126 Z2388 126),(R (R Z5684 u109 109) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3452,(R Z6863 u99 99),Z3452,Z3452⟩⟩,⟨⟨Z811,(R (R Z4817 u76 76) u93 93),Z811,Z811⟩,⟨Z1818,(R (R Z5227 u93 93) u109 109),Z1818,Z1818⟩,⟨(R u55 Z2619 55),(R (R Z5819 u109 109) u117 117),(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3735,Z7084,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3809,(R Z7252 u28 28),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R (R Z4845 u76 76) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z1838 44),Z5262,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2672,Z5898,Z2672,Z2672⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4131 u20 20) u84 84),(R (R Z7749 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4929 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5473 u109 109),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u121 Z2954 121),Z6260,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4416 u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1391,(R (R Z5033 u109 109) u120 120),Z1391,Z1391⟩,⟨(R u44 Z2243 44),Z5591,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3320,(R Z6724 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z669,(R Z4745 u76 76),Z669,Z669⟩,⟨(R u1 Z1678 1),(R (R Z5142 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5727 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3550,Z6901,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7357 u28 28),(R u65 Z28 65)⟩,⟨Z956,(R Z4863 u76 76),Z956,Z956⟩,⟨Z1893,(R (R Z5289 u109 109) u120 120),Z1893,Z1893⟩,⟨(R Z2716 u84 84),Z6000,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z291,(R (R Z4171 u20 20) u84 84),(R Z7830 u99 99),Z291⟩,⟨(R Z1205 u20 20),Z4961,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2058,Z5497,Z2058,Z2058⟩,⟨(R u57 Z3020 57),Z6408,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4543 u120 120),Z440,Z440⟩,⟨(R Z1472 u61 61),(R (R Z5064 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u44 Z2259 44),Z5619,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3372,Z6773,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4770 u76 76) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1738,(R (R Z5163 u20 20) u84 84),Z1738,Z1738⟩,⟨(R u57 Z2509 57),Z5756,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,Z6950,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z7590 u28 28) u99 99),(R u1 Z44 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4884 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1939,(R Z5424 u93 93),Z1939,Z1939⟩,⟨(R u62 Z2787 62),Z6072,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4214,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z4981,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),(R Z5523 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z6484,Z3071,Z3071⟩⟩,⟨⟨Z514,(R Z4608 u117 117),Z514,Z514⟩,⟨(R u63 Z1569 63),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2348,Z5666,Z2348,Z2348⟩,⟨Z3420,(R (R Z6841 u28 28) u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u80 Z788 80),(R Z4802 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1759,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1759,Z1759⟩,⟨Z2590,(R Z5794 u109 109),Z2590,Z2590⟩,⟨Z3675,(R Z6996 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R Z7688 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R (R Z4910 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1969,Z5447,Z1969,Z1969⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6184,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4328,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),Z5006,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5552 u93 93),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u126 Z3198 126),Z6580,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z602,(R Z4683 u120 120),Z602,Z602⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5120 u20 20) u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z5694 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3489,Z6875,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R Z5233 u93 93),Z1822,Z1822⟩,⟨(R u55 Z2630 55),(R (R Z5829 u109 109) u120 120),(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3754,(R Z7128 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R Z7275 u99 99),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R Z4850 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1863,Z5268,Z1863,Z1863⟩,⟨Z2680,Z5930,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7761 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z4933 u117 117),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u71 Z2018 71),(R Z5477 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6276,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R Z5038 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2247 44),Z5598,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3325,Z6740,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1703 65),(R (R Z5148 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u44 Z2455 44),(R Z5734 u117 117),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3579,(R Z6907 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7491 u28 28),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z4868 u76 76) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5298,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u55 Z2723 55),Z6020,(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨Z295,(R (R (R Z4178 u20 20) u84 84) u120 120),Z295,Z295⟩,⟨Z1222,(R Z4968 u93 93),Z1222,Z1222⟩,⟨Z2071,(R Z5509 u93 93),Z2071,Z2071⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6420,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4575 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1510 62),(R (R Z5068 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u44 Z2264 44),(R (R Z5628 u109 109) u117 117),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3378,(R Z6808 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R Z4774 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R (R Z5765 u109 109) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z6972 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4004 u76 76),(R Z7595 u28 28),(R u65 Z65 65)⟩,⟨Z1077,(R Z4889 u76 76),Z1077,Z1077⟩,⟨Z1951,Z5431,Z1951,Z1951⟩,⟨(R u126 Z2815 126),Z6092,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4223 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1322 90),(R Z4987 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2125 121),(R (R Z5528 u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3115,(R Z6508 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z535,(R Z4623 u109 109),Z535,Z535⟩,⟨(R Z1600 u93 93),(R (R (R Z5104 u20 20) u84 84) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2358 62),(R Z5672 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,Z6848,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z800 80),(R Z4806 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1763,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1763,Z1763⟩,⟨Z2602,(R Z5803 u117 117),Z2602,Z2602⟩,⟨Z3696,(R Z7017 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z156,Z4080,Z7703,Z156⟩,⟨Z1115,(R (R Z4915 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1974,Z5452,Z1974,Z1974⟩,⟨(R u55 Z2884 55),Z6200,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4356 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,Z5010,Z1370,Z1370⟩,⟨(R u44 Z2194 44),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6620,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z615,(R Z4716 u117 117),Z615,Z615⟩,⟨(R u80 Z1640 80),(R (R Z5125 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u63 Z2407 63),Z5700,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3503,Z6887,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R Z4829 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1826 44),Z5240,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2648,(R (R Z5847 u117 117) u120 120),Z2648,Z2648⟩,⟨Z3775,(R Z7153 u99 99),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7333 u28 28),(R u65 Z19 65)⟩,⟨(R u90 Z910 90),(R Z4854 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5274 u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2691 u20 20),Z5964,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z247,(R (R Z4144 u20 20) u84 84),(R Z7780 u99 99),Z247⟩,⟨(R u71 Z1163 71),Z4953,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R (R Z5484 u109 109) u117 117),Z2042,Z2042⟩,⟨(R u121 Z2962 121),Z6360,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4478,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,Z5045,Z1450,Z1450⟩,⟨(R u44 Z2251 44),Z5608,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3339,Z6755,Z3339,Z3339⟩⟩,⟨⟨Z687,(R (R (R Z4759 u20 20) u76 76) u84 84),Z687,Z687⟩,⟨Z1713,(R (R Z5152 u20 20) u84 84),Z1713,Z1713⟩,⟨(R u80 Z2484 80),(R Z5739 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3595,Z6919,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,Z7513,(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4872 u76 76) u117 117),Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5303 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2744 u61 61),Z6036,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4184 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u120 120),(R Z4972 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2079 u120 120),(R Z5514 u93 93),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3034 57),Z6440,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4580 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1553,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1553,Z1553⟩,⟨Z2304,(R Z5644 u120 120),Z2304,Z2304⟩,⟨Z3385,Z6824,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4778 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1750,(R (R Z5173 u20 20) u84 84),Z1750,Z1750⟩,⟨(R Z2556 u117 117),(R Z5779 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,Z6979,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4016 u76 76),(R Z7616 u99 99),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z4895 u76 76) u120 120),Z1082,Z1082⟩,⟨Z1959,Z5436,Z1959,Z1959⟩,⟨(R u55 Z2826 55),Z6128,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u71 Z325 71),Z4236,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4994 u109 109),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 Z2147 44),(R Z5537 u93 93),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6536 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4636 u109 109) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1604 u127 127),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2365 62),(R Z5677 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,(R Z6856 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4811 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1788,Z5215,Z1788,Z1788⟩,⟨(R Z2610 u122 122),(R Z5808 u120 120),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3727,Z7044,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4091 u109 109),(R (R Z7734 u28 28) u99 99),(R Z165 u20 20)⟩,⟨(R Z1126 u94 94),(R (R Z4919 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1981 7),Z5459,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2904 u64 64),Z6224,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4390 u93 93) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R Z5018 u120 120),Z1375,Z1375⟩,⟨Z2228,(R Z5575 u93 93),Z2228,Z2228⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6656,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4737 u76 76) u93 93),Z626,Z626⟩,⟨(R u80 Z1652 80),(R (R Z5131 u20 20) u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u63 Z2415 63),(R Z5709 u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3519,(R Z6891 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4835 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z5248,Z1830,Z1830⟩,⟨(R Z2663 u99 99),(R (R Z5857 u117 117) u120 120),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3795,(R Z7178 u28 28),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z7227,(R u1 Z5 1)⟩,⟨Z859,(R (R Z4841 u76 76) u109 109),Z859,Z859⟩,⟨(R u44 Z1835 44),Z5256,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2668,(R (R Z5869 u117 117) u120 120),Z2668,Z2668⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4112 u120 120),(R Z7742 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z4926,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z5469 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6248,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4408 u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,(R Z5026 u120 120),Z1388,Z1388⟩,⟨(R (R Z2239 u99 99) u108 108),Z5588,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3317,Z6717,Z3317,Z3317⟩⟩,⟨⟨Z652,(R Z4742 u76 76),Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z5136 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5718,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3545,Z6896,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,Z7340,(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R (R Z4860 u76 76) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,(R Z5281 u117 117),Z1879,Z1879⟩,⟨(R Z2713 u120 120),Z5988,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z287,(R (R Z4162 u20 20) u84 84),(R Z7821 u99 99),Z287⟩,⟨Z1197,(R Z4958 u109 109),Z1197,Z1197⟩,⟨Z2054,(R Z5491 u120 120),Z2054,Z2054⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6384,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4504 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u61 61),(R (R Z5061 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u44 Z2256 44),Z5615,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3355,Z6767,Z3355,Z3355⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1734,(R (R Z5159 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u80 Z2500 80),(R Z5753 u109 109),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3615,(R Z6925 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3976 u76 76),(R Z7578 u28 28),(R u1 Z41 1)⟩,⟨Z1049,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1049,Z1049⟩,⟨Z1928,(R Z5421 u93 93),Z1928,Z1928⟩,⟨(R u62 Z2781 62),Z6060,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4203,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4977 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2086 57),(R Z5519 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6468 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4595,Z493,Z493⟩,⟨(R u63 Z1563 63),(R (R Z5096 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2319 u61 61),(R Z5659 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3413,Z6836,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4799 u76 76) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1756,Z1756⟩,⟨Z2584,(R Z5790 u109 109),Z2584,Z2584⟩,⟨Z3663,(R Z6992 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4039 u76 76) u120 120),(R Z7647 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,(R (R (R Z4907 u20 20) u84 84) u93 93),Z1101,Z1101⟩,⟨Z1965,Z5444,Z1965,Z1965⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6160,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,Z5002,Z1355,Z1355⟩,⟨Z2180,(R (R Z5548 u93 93) u120 120),Z2180,Z2180⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6560 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4663 u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5115 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),(R Z5685 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,(R Z6864 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5230 u93 93),Z1819,Z1819⟩,⟨(R u55 Z2620 55),(R (R Z5820 u109 109) u120 120),(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3738,(R Z7097 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,Z7260,(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4846 u76 76) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1856,(R Z5264 u117 117),Z1856,Z1856⟩,⟨Z2674,Z5902,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4132 u20 20) u84 84),(R (R Z7751 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z4930,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5474,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u121 Z2955 121),Z6264,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4430,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,(R Z5034 u109 109),Z1392,Z1392⟩,⟨(R u44 Z2244 44),Z5592,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3321,Z6725,Z3321,Z3321⟩⟩,⟨⟨Z670,(R (R Z4748 u76 76) u120 120),Z670,Z670⟩,⟨(R u65 Z1692 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),(R (R Z5729 u109 109) u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3551,Z6903,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7359 u28 28),(R u65 Z29 65)⟩,⟨Z958,(R (R Z4864 u76 76) u117 117),Z958,Z958⟩,⟨Z1894,(R Z5294 u117 117),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6004 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z292,(R (R (R Z4174 u20 20) u84 84) u117 117),Z292,Z292⟩,⟨Z1206,Z4964,Z1206,Z1206⟩,⟨Z2061,(R Z5499 u117 117),Z2061,Z2061⟩,⟨(R u57 Z3021 57),(R Z6409 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z453,Z4548,Z453,Z453⟩,⟨(R Z1473 u61 61),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u44 Z2260 44),(R Z5621 u117 117),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3373,Z6794,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z4771 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1739,Z1739⟩,⟨(R u57 Z2512 57),(R Z5757 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z6957,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3982 u76 76),(R Z7591 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4885 u76 76) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1943,(R Z5426 u93 93),Z1943,Z1943⟩,⟨(R u62 Z2789 62),(R Z6076 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4216,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z4982,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z5525 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6496 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z515,(R Z4610 u120 120),Z515,Z515⟩,⟨Z1574,(R (R Z5100 u20 20) u84 84),Z1574,Z1574⟩,⟨(R u62 Z2351 62),(R Z5668 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,(R Z6843 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z794 80),(R Z4803 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1760,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1760,Z1760⟩,⟨Z2596,(R Z5798 u117 117),Z2596,Z2596⟩,⟨Z3689,Z7003,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4063,(R Z7692 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z4911 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1971,Z5448,Z1971,Z1971⟩,⟨(R u55 Z2848 55),Z6188,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨Z334,(R Z4339 u109 109),Z334,Z334⟩,⟨(R Z1364 u28 28),Z5007,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2187 u122 122),(R Z5557 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3201 126),Z6584,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z605,(R Z4696 u117 117),Z605,Z605⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5122 u20 20) u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2401,(R Z5695 u120 120),Z2401,Z2401⟩,⟨Z3498,Z6876,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4824 u76 76) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u44 Z1823 44),Z5235,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u55 Z2631 55),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3756,(R Z7132 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R Z7276 u99 99),(R u1 Z16 1)⟩,⟨(R u90 Z907 90),(R (R Z4851 u76 76) u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5269 u109 109),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2683,Z5942,Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4139 u20 20) u84 84),(R Z7769 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z4934 u120 120),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z5478 u120 120),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u121 Z2959 121),Z6284,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4447,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R Z5039 u120 120),Z1427,Z1427⟩,⟨(R u44 Z2248 44),Z5601,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3326,(R Z6741 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u44 Z2459 44),(R Z5735 u120 120),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3589,Z6909,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z7503,(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z4869 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u109 109),(R Z5299 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u55 Z2731 55),Z6024,(R u55 Z2731 55),(R u55 Z2731 55)⟩⟩,⟨⟨Z296,(R (R (R Z4180 u20 20) u84 84) u120 120),Z296,Z296⟩,⟨(R Z1229 u84 84),(R Z4969 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2074,(R Z5511 u93 93),Z2074,Z2074⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6424 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4576 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1515 62),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u44 Z2266 44),(R Z5634 u117 117),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3380,(R Z6811 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4775 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1744,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z5769,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z6973,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u76 76),(R Z7612 u99 99),(R u65 Z66 65)⟩,⟨Z1078,(R (R Z4890 u76 76) u117 117),Z1078,Z1078⟩,⟨Z1954,Z5433,Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z6104,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4224 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1328 90),(R Z4988 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2131 u109 109),(R (R Z5529 u93 93) u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6512,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z538,(R Z4624 u109 109),Z538,Z538⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2360 62),Z5673,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,(R Z6849 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z804 80),(R Z4807 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1764,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1764,Z1764⟩,⟨Z2605,(R Z5804 u120 120),Z2605,Z2605⟩,⟨Z3708,(R Z7020 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4082,(R Z7705 u99 99),(R Z162 u20 20)⟩,⟨Z1118,(R (R Z4916 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1975,(R Z5456 u109 109),Z1975,Z1975⟩,⟨(R u55 Z2885 55),(R Z6208 u99 99),(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4359 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5013 u109 109),Z1372,Z1372⟩,⟨(R u44 Z2196 44),(R (R Z5568 u93 93) u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u63 (R u55 Z3228 55) 63),(R Z6632 u99 99),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨Z620,(R Z4724 u120 120),Z620,Z620⟩,⟨(R u80 Z1642 80),(R (R Z5127 u20 20) u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2408,(R (R Z5702 u117 117) u120 120),Z2408,Z2408⟩,⟨Z3505,Z6888,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R Z4831 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1827 44),Z5241,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2660 u99 99) u119 119),(R Z5850 u120 120),(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,⟨Z3776,(R Z7155 u99 99),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z7334,(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z4855 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5275,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2694,Z5968,Z2694,Z2694⟩⟩,⟨⟨Z267,(R (R Z4151 u20 20) u84 84),(R Z7798 u99 99),Z267⟩,⟨(R u71 Z1167 71),Z4954,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,(R Z5486 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z6368,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4480,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,(R Z5047 u117 117),Z1455,Z1455⟩,⟨(R u44 Z2252 44),Z5610,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3341,Z6756,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1723,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1723,Z1723⟩,⟨Z2488,(R Z5740 u120 120),Z2488,Z2488⟩,⟨Z3596,Z6920,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7520,(R u1 Z37 1)⟩,⟨Z1032,(R (R Z4873 u76 76) u120 120),Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5304 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2772,Z6040,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4973 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),(R Z5515 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3046 121),Z6452,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,Z4584,Z484,Z484⟩,⟨Z1554,(R (R Z5089 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2310,(R (R Z5647 u117 117) u120 120),Z2310,Z2310⟩,⟨Z3386,Z6830,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z4779 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1752,Z1752⟩,⟨Z2560,(R Z5780 u120 120),Z2560,Z2560⟩,⟨Z3647,Z6980,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4020 u76 76) u109 109),Z7621,(R u65 Z70 65)⟩,⟨Z1086,(R (R (R Z4898 u76 76) u117 117) u120 120),Z1086,Z1086⟩,⟨Z1960,Z5438,Z1960,Z1960⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6136,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4239 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z4995,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 Z2151 44),(R (R Z5538 u93 93) u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6544 u28 28) u99 99),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4640 u109 109) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),Z5678,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,Z6858,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4813 u76 76) u93 93),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1789,(R Z5222 u93 93),Z1789,Z1789⟩,⟨(R Z2611 u122 122),Z5809,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3729,Z7056,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4099,(R Z7736 u28 28),(R Z166 u20 20)⟩,⟨(R Z1127 u94 94),Z4922,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5460 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2936 57),Z6228,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4392 u93 93) u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1376,Z5019,Z1376,Z1376⟩,⟨Z2234,(R (R Z5577 u93 93) u117 117),Z2234,Z2234⟩,⟨(R u126 Z3302 126),Z6664,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4738 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1654 u94 94),(R (R Z5132 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2417 63),Z5710,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3521,Z6892,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R Z4836 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5249,Z1831,Z1831⟩,⟨(R (R Z2664 u99 99) u119 119),(R Z5860 u120 120),(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,⟨Z3799,Z7203,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R Z7248 u28 28),(R u1 Z6 1)⟩,⟨Z864,(R Z4842 u76 76),Z864,Z864⟩,⟨(R u44 Z1836 44),(R Z5260 u109 109),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2669,Z5878,Z2669,Z2669⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4116,(R Z7743 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z4927,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5470 u120 120),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u57 Z2947 57),Z6252,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4409 u93 93) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1389,Z5027,Z1389,Z1389⟩,⟨(R (R Z2240 u99 99) u108 108),Z5589,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3318,Z6719,Z3318,Z3318⟩⟩,⟨⟨Z657,(R (R Z4743 u76 76) u109 109),Z657,Z657⟩,⟨(R u1 Z1674 1),(R (R Z5138 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2449 u109 109),Z5719,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3546,Z6898,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7343 u28 28),(R u65 Z26 65)⟩,⟨Z943,(R Z4861 u76 76),Z943,Z943⟩,⟨Z1885,(R Z5282 u120 120),Z1885,Z1885⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5992 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z288,(R (R Z4168 u20 20) u84 84),(R Z7824 u99 99),Z288⟩,⟨Z1202,Z4959,Z1202,Z1202⟩,⟨Z2055,Z5494,Z2055,Z2055⟩,⟨Z3018,Z6392,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4524 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u61 61),(R (R Z5062 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u44 Z2257 44),(R Z5617 u109 109),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3357,(R Z6769 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z705,(R (R (R Z4766 u20 20) u76 76) u84 84),Z705,Z705⟩,⟨Z1735,(R (R Z5160 u20 20) u84 84),Z1735,Z1735⟩,⟨(R Z2501 u108 108),Z5754,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3616,Z6926,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7588 u28 28),(R u1 Z42 1)⟩,⟨Z1050,(R (R Z4881 u76 76) u109 109),Z1050,Z1050⟩,⟨Z1931,(R Z5422 u93 93),Z1931,Z1931⟩,⟨(R u62 Z2783 62),(R Z6064 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4208,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4979,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2089 57),(R Z5521 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6472,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z500,Z4603,Z500,Z500⟩,⟨Z1564,(R (R Z5097 u20 20) u84 84),Z1564,Z1564⟩,⟨(R Z2320 u61 61),Z5663,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3415,(R Z6839 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R Z4800 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1757,Z1757⟩,⟨Z2586,(R (R Z5792 u109 109) u117 117),Z2586,Z2586⟩,⟨Z3665,(R Z6993 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4042 u76 76),(R Z7650 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z4908 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1966,Z5445,Z1966,Z1966⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6172,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4315 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z5003,Z1358,Z1358⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5549 u93 93),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 Z3195 126),Z6572,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u44 Z561 44),Z4668,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5116 u20 20) u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z5691,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3456,(R Z6866 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4820 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1820 44),(R (R Z5231 u93 93) u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2623,(R Z5826 u109 109),Z2623,Z2623⟩,⟨Z3739,Z7107,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3821,(R Z7265 u99 99),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R Z4847 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1857,(R Z5265 u120 120),Z1857,Z1857⟩,⟨Z2677,Z5906,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4133 u20 20) u84 84) u93 93),(R (R Z7752 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),Z4931,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u71 Z2007 71),Z5475,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z6268 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4434,Z387,Z387⟩,⟨Z1393,Z5036,Z1393,Z1393⟩,⟨(R u44 Z2245 44),(R Z5594 u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3322,Z6726,Z3322,Z3322⟩⟩,⟨⟨(R Z676 u16 16),(R Z4749 u76 76),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1694 65),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5730 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3572,Z6905,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z7364,(R u65 Z30 65)⟩,⟨Z961,(R (R Z4865 u76 76) u120 120),Z961,Z961⟩,⟨Z1895,(R Z5295 u120 120),Z1895,Z1895⟩,⟨(R (R Z2718 u84 84) u120 120),Z6008,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z293,(R (R (R Z4175 u20 20) u84 84) u117 117),Z293,Z293⟩,⟨(R Z1207 u20 20),(R Z4966 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2067,(R Z5500 u120 120),Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R Z6412 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4554,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1504 62),(R (R Z5066 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u44 Z2261 44),(R Z5622 u120 120),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3375,Z6795,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4772 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z5759,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z6961 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3984 u76 76),(R Z7592 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4886 u76 76) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1948,(R (R Z5427 u93 93) u117 117),Z1948,Z1948⟩,⟨(R u62 Z2790 62),Z6080,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4218,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1316 90),Z4984,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2119 121),(R Z5526 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3104,Z6500,Z3104,Z3104⟩⟩,⟨⟨Z517,(R Z4611 u120 120),Z517,Z517⟩,⟨Z1584,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1584,Z1584⟩,⟨(R u62 Z2354 62),(R Z5669 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,(R Z6845 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z798 80),(R Z4804 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1761,(R (R Z5185 u20 20) u84 84),Z1761,Z1761⟩,⟨Z2598,(R Z5799 u120 120),Z2598,Z2598⟩,⟨Z3690,Z7010,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4064,Z7699,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1112,Z1112⟩,⟨Z1972,(R Z5450 u117 117),Z1972,Z1972⟩,⟨(R u55 Z2879 55),Z6192,(R u55 Z2879 55),(R u55 Z2879 55)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4340 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,(R Z5008 u117 117),Z1368,Z1368⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5561 u93 93) u109 109),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 Z3202 126),Z6592,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z606,(R (R Z4711 u117 117) u120 120),Z606,Z606⟩,⟨Z1637,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1637,Z1637⟩,⟨Z2402,Z5696,Z2402,Z2402⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z828 1),(R Z4826 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1824,Z5237,Z1824,Z1824⟩,⟨(R u55 Z2632 55),(R Z5843 u117 117),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3759,Z7140,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z7320,(R u1 Z17 1)⟩,⟨(R u90 Z908 90),(R Z4852 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5270,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2689 u20 20),Z5956,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4140 u20 20) u84 84),(R Z7777 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z4935,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5479,Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z6352,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4455 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1433 90),Z5042,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2249 44),Z5602,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3328,Z6743,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1706 u99 99),(R (R Z5150 u20 20) u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5736,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3591,(R Z6910 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7505 u99 99),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R Z4870 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5300 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u55 Z2732 55),Z6029,(R u55 Z2732 55),(R u55 Z2732 55)⟩⟩,⟨⟨Z297,(R (R Z4182 u20 20) u84 84),Z297,Z297⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4970 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R Z5512 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3032 57),Z6428,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z4578 u120 120),Z473,Z473⟩,⟨(R u62 Z1516 62),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u44 Z2267 44),(R Z5639 u117 117),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3382,Z6813,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4776 u76 76) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1746,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z5770 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z6974,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u76 76),(R Z7613 u99 99),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z4891 u76 76) u120 120),Z1079,Z1079⟩,⟨Z1956,Z5434,Z1956,Z1956⟩,⟨(R u126 Z2818 126),Z6120,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4227,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4991,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2136,(R Z5530 u93 93),Z2136,Z2136⟩,⟨(R Z3119 u122 122),Z6516,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4627 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2362 62),Z5674,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,Z6851,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4809 u76 76) u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1773,(R Z5208 u93 93),Z1773,Z1773⟩,⟨(R Z2607 u122 122),Z5805,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3713,Z7022,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,Z4086,(R Z7713 u99 99),Z163⟩,⟨(R Z1123 u94 94),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1976,Z5457,Z1976,Z1976⟩,⟨(R u55 Z2888 55),Z6212,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4371 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,Z5014,Z1373,Z1373⟩,⟨(R u44 Z2198 44),(R (R Z5569 u93 93) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 (R u55 Z3229 55) 63),(R Z6636 u99 99),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨Z621,(R Z4734 u76 76),Z621,Z621⟩,⟨(R u80 Z1649 80),(R (R Z5128 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u63 Z2411 63),(R Z5705 u120 120),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3506,Z6889,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z845 65),(R Z4832 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R Z5244 u120 120),Z1828,Z1828⟩,⟨(R Z2661 u119 119),(R Z5854 u120 120),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3778,Z7158,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7335,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4856 u76 76) u120 120),Z917,Z917⟩,⟨(R Z1870 u108 108),(R Z5277 u109 109),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2695,Z5976,Z2695,Z2695⟩⟩,⟨⟨Z268,(R (R Z4154 u20 20) u84 84),(R Z7800 u99 99),Z268⟩,⟨(R u71 Z1169 71),Z4955,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2047,Z5488,Z2047,Z2047⟩,⟨(R (R u121 Z2964 121) u122 122),Z6372,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4484 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R Z5048 u120 120),Z1459,Z1459⟩,⟨(R u44 Z2253 44),Z5611,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3351,(R Z6757 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1724,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1724,Z1724⟩,⟨(R u80 Z2489 80),Z5741,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3610,(R Z6922 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R Z7532 u99 99),(R u1 Z38 1)⟩,⟨Z1044,(R Z4874 u76 76),Z1044,Z1044⟩,⟨Z1924,(R (R Z5307 u117 117) u120 120),Z1924,Z1924⟩,⟨(R u62 Z2774 62),Z6048,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4196,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4974 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),(R Z5516 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3047 121),(R Z6456 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4590 u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1556,(R (R Z5090 u20 20) u84 84),Z1556,Z1556⟩,⟨Z2313,Z5654,Z2313,Z2313⟩,⟨Z3388,Z6831,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4780 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1753,Z1753⟩,⟨Z2576,(R (R Z5783 u117 117) u120 120),Z2576,Z2576⟩,⟨Z3649,Z6983,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4022 u76 76),Z7634,(R u65 Z71 65)⟩,⟨Z1088,(R (R Z4901 u76 76) u120 120),Z1088,Z1088⟩,⟨Z1961,(R Z5439 u117 117),Z1961,Z1961⟩,⟨(R u55 Z2828 55),(R Z6144 u99 99),(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4240 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z4998 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2161,(R Z5542 u93 93),Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z6548 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z545,(R Z4644 u109 109),Z545,Z545⟩,⟨Z1606,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1606,Z1606⟩,⟨(R u62 Z2368 62),(R Z5680 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,Z6860,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4814 u76 76) u93 93),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1790,(R Z5224 u93 93),Z1790,Z1790⟩,⟨(R Z2612 u122 122),(R (R Z5811 u117 117) u120 120),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3732,Z7062,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4107 u117 117),(R Z7738 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),(R Z4923 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1986 7),Z5464,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6240,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4402 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,(R Z5021 u109 109),Z1377,Z1377⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5578 u93 93) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3303 126),Z6680,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4739 u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1659,(R (R Z5133 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2423,(R Z5713 u117 117),Z2423,Z2423⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),(R Z4838 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1832 44),Z5251,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2665 u99 99) u119 119),(R (R Z5863 u117 117) u120 120),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3800,Z7204,Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35129 ok35129)
