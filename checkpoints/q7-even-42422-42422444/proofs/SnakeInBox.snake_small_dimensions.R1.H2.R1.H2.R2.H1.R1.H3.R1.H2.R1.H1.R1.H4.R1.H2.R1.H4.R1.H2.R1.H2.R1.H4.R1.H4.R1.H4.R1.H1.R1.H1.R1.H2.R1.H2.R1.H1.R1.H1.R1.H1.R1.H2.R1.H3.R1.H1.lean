import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31018 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819740903148535836) (lf 108863060230186) (lf 155653)) (node (lf 55528088969221) (lf 8855355973274968883224) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120453641) (lf 8043681230626878980140) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545428901930) (lf 981894677983346760) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1269899) (lf 100064618512438) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 8855256896282189807644) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 8265006136212335362102) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 8412697199984778100822) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 112155823800331) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 8855464061865049227292) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 864793391090106426) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309863) (lf 6493929530858903093260) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 918817891967893528) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 126450682986536) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 918839882737614912) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424615) (lf 130851950936086) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204363) (lf 1035913683047514123) (lf 114362363281476) (lf 1204363)) (node (lf 127005875298467) (lf 8412724187497681911832) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 1026915279752036396) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 8265105227498765598796) (lf 15906726093) (lf 15906726093))) (node (node (lf 6346382602072256233604) (lf 918836587893719098) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 864776895999770652) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418129) (lf 8265060179407863906358) (lf 62127843418129) (lf 62127843418129)) (node (lf 25233924214) (lf 1053959968602800214) (lf 25233924214) (lf 25233924214))) (node (node (lf 84022336846697872777953286) (lf 131948912214023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341787) (lf 1035922479140667432) (lf 4228341787) (lf 4228341787)) (node (lf 1558295504352788506) (lf 8486421110491804434490) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162439) (lf 90169349013516) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 8264916047727113371672) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 123153356161064) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 105561170018368) (lf 15369789603) (lf 15369789603)) (node (lf 3359091) (lf 7674755346455666966554) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 117657073008680) (lf 7674755370644922777670) (lf 11074117765)) (node (lf 102816082665643) (lf 918820090991149084) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 8855419034664868462636) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090855) (lf 8634103159368411021388) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433735) (lf 918839886428602432) (lf 1433735) (lf 1433735)) (node (lf 62125695639569) (lf 900805695434719260) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085556881) (lf 8412679167994082541622) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 1035951067651424352) (lf 3260675) (lf 3260675))) (node (node (lf 153933775577096) (lf 1035951066443415563) (lf 153933775577096) (lf 153933775577096)) (node (lf 532525) (lf 102260219002920) (lf 532525) (lf 532525)) (node (lf 14832853197) (lf 8634040099078023069754) (lf 14832853197) (lf 14832853197)) (node (lf 3244369) (lf 7453178242589612261398) (lf 3244369) (lf 3244369))) (node (node (lf 88521223381137) (lf 7084387477402337886232) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571875973) (lf 8264961094718503436332) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497435301) (lf 8486529200181396406336) (lf 130307497435301) (lf 130307497435301)) (node (lf 3416479) (lf 108862389141536) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 94567060373548) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703019) (lf 8043555121041219354652) (lf 3288703019) (lf 3288703019)) (node (lf 8707854109071898132620) (lf 7379535399074901999670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317723713616) (lf 119854821228628) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 9731940489) (lf 1080969472745799744) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 85769960718364) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 8634112154473037873206) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 91268592222216) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539944263818) (lf 128652189565034) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 105561169854504) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321431) (lf 1026922977675739194) (lf 15101321431) (lf 15101321431)) (node (lf 3539291) (lf 7674638250666331865110) (lf 3539291) (lf 3539291))) (node (node (lf 2885984291) (lf 8412580072309605793816) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 8855274919476792344620) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 8633995070778330677320) (lf 127008828350631) (lf 127008828350631)) (node (lf 918817895927611416) (lf 114360215797796) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 548875) (lf 900805696441352220) (lf 114361021104176) (lf 548875)) (node (lf 15369281699) (lf 1053925882802634776) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 900814491527741484) (lf 13490512069) (lf 13490512069)) (node (lf 130307900137643) (lf 8634103157169387765832) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 42334217805837) (lf 1026920779659116598) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 7527109337371195686940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 864791192066850870) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 981902374564741206) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1026932874555457612) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1035913684256079900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 8043681238323460374586) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244331) (lf 7453160222693544607756) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 1008889885857480728) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 981902372551442472) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095056) (lf 8412634137495366893632) (lf 123709958095056) (lf 123709958095056)) (node (lf 3441003) (lf 90170288537626) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 85771236081692) (lf 114362765934666) (lf 1597587)) (node (lf 1035927981061849222) (lf 1008889887468552216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461699) (lf 94566053740588) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177901) (lf 963882478497087564) (lf 16175177901) (lf 16175177901))) (node (node (lf 385041) (lf 981886982677020730) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 8486367050803601473564) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 8855355989767643299894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941725) (lf 1008926171352268890) (lf 1941725) (lf 1941725))) (node (node (lf 118207768879251) (lf 9060679764) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834533905444192282) (lf 837769590141796392) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610379350171) (lf 963872580610719802) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293511) (lf 93467883945996) (lf 3293511) (lf 3293511))) (node (node (lf 35736342732825) (lf 774702706844860440) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505183301) (lf 125352379449384) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 8486466149786613104704) (lf 15772442819) (lf 15772442819)) (node (lf 3506547) (lf 130852219371546) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221798021) (lf 128652189450280) (lf 114362497499206) (lf 13221798021)) (node (lf 129205167038635) (lf 1026906483658653724) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301387) (lf 8634085127377715462188) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194343) (lf 8855473095452583051340) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695919) (lf 105562445086784) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 8412634117704157593628) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178546321) (lf 963870383869182006) (lf 132505178546321) (lf 132505178546321)) (node (lf 3482023) (lf 8855491123045232099428) (lf 3482023) (lf 3482023))) (node (node (lf 87971199107208) (lf 123154631426144) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738356244535) (lf 1026922976333217832) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 8412697184591615311930) (lf 14832738461) (lf 14832738461)) (node (lf 3473749) (lf 87970996813846) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454621) (lf 7896044216647034552344) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 8855256905078282829868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 8634112159970596012096) (lf 61029808136231) (lf 61029808136231)) (node (lf 102263909990407) (lf 91270471270436) (lf 102263909990407) (lf 102263909990407)))) (node (node (node (lf 110511187435657) (lf 981879286095626284) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020251149) (lf 8633850931400998748188) (lf 3020251149) (lf 3020251149)) (node (lf 5436465227) (lf 8043618185729653817398) (lf 5436465227) (lf 5436465227)) (node (lf 16175194349) (lf 1080987063388209236) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715081) (lf 918844284206678088) (lf 10805715081) (lf 10805715081)) (node (lf 1532083) (lf 8634040082585348653084) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 1053942376416755766) (lf 14430134467) (lf 14430134467)) (node (lf 3211543) (lf 96766150443016) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 6715317487938654404632) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 112155823800360) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 8855491099955487916090) (lf 14967070935) (lf 14967070935)) (node (lf 3408225) (lf 7305793441184017317910) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 7527172385566955733016) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 864785692092792876) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504023753) (lf 1008916274136907848) (lf 15504023753) (lf 15504023753)) (node (lf 83572212531224) (lf 107763280150566) (lf 83572212531224) (lf 83572212531224))))) (node (node (node (node (lf 1106053) (lf 85767544340487) (lf 108863462883376) (lf 1106053)) (node (lf 1026915284114751620) (lf 8412679151501408124952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 936859236700815496) (lf 8265060173910305767468) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 129207851638955) (lf 963882476215369804) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017453136398098442) (lf 1053942377423388726) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 8264979100320919928860) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 8043681236124437119030) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 8486529212276024311894) (lf 1728691) (lf 1728691))) (node (node (lf 1253509) (lf 123154362794068) (lf 1253509) (lf 1253509)) (node (lf 100617327796375) (lf 819749693805658152) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060220711062) (lf 8633977048683239768122) (lf 122060220711062) (lf 122060220711062)) (node (lf 3408183) (lf 7453178237092054122508) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 83570937102360) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1080981565829988392) (lf 14161584323) (lf 14161584323)) (node (lf 123709823778976) (lf 918839885153534016) (lf 123709823778976) (lf 123709823778976)) (node (lf 3285391) (lf 7674638252865355120666) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 102263909990440) (lf 1818718) (lf 2483101701)) (node (lf 26940786663433) (lf 1026904285978066968) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478226456714) (lf 8486466138791496826924) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8855504637150434525356) (lf 8634058123372137234508) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1187975) (lf 1035930178205564986) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 7527172387765978988572) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1008906378532257846) (lf 132505178595533) (lf 132505178595533)) (node (lf 1949886) (lf 1026940569861783642) (lf 1949886) (lf 1949886))) (node (node (lf 6715326495144419672198) (lf 1080981567642140758) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 963870381587218472) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1035930175722389562) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 111060070252556) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293657) (lf 819738700702728216) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021381) (lf 131949449314344) (lf 55531042021381) (lf 55531042021381)) (node (lf 195719848542276) (lf 8265123235300205346880) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408249) (lf 7453277327278972731424) (lf 3408249) (lf 3408249)))) (node (node (node (lf 319495) (lf 837764098019508268) (lf 114362765934666) (lf 319495)) (node (lf 129205167022243) (lf 85769960357916) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301381) (lf 1026915281094344748) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943847) (lf 1008923970718318676) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731789) (lf 1008911878707740736) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 918820093944234012) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 981884782378696758) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211529) (lf 1080990362460094566) (lf 3211529) (lf 3211529))) (node (node (lf 102815008792731) (lf 1053967666459263076) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 102262634922024) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034767) (lf 981886981401952314) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424599) (lf 8781370837496880168982) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454609) (lf 8633913979596758794264) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 7527109346167288709164) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 1053947873974894656) (lf 16040911075) (lf 16040911075)) (node (lf 83571943735320) (lf 93469494558756) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 900803497552822404) (lf 1080958477629521964) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020201997) (lf 7084369465202851627036) (lf 3020201997) (lf 3020201997)) (node (lf 5302214727) (lf 8633913996089433210934) (lf 5302214727) (lf 5302214727)) (node (lf 16175194289) (lf 1080989262411497556) (lf 16175194289) (lf 16175194289))) (node (node (lf 14027071633) (lf 963880280480464968) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 8486484144393913319452) (lf 12282388643) (lf 12282388643)) (node (lf 981902380672499858) (lf 864793388674187322) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3424537) (lf 108860778528776) (lf 3424537) (lf 3424537))) (node (node (lf 10537361549) (lf 8412417942723020161048) (lf 10537361549) (lf 10537361549)) (node (lf 4362477601) (lf 1026932871938015272) (lf 4362477601) (lf 4362477601)) (node (lf 14967038159) (lf 900825484228100160) (lf 14967038159) (lf 14967038159)) (node (lf 3375461) (lf 7453376400973216923670) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 8486403077401597247512) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 8412580083304722071596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16108011748) (lf 1080973869248577608) (lf 16108011748) (lf 16108011748)) (node (lf 1026904286984699928) (lf 107763280150566) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1597573) (lf 963856091493089308) (lf 122057602613296) (lf 1597573)) (node (lf 56628540153895) (lf 8486484142194890063896) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 918828890037256236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 1053954470104957004) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112711552868493) (lf 1080963975456096310) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 8855274910680699322396) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 900819989085880374) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 8634112172065223917654) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 125353654517844) (lf 30238247673875) (lf 30238247673875)) (node (lf 104465886920854) (lf 918828887084204072) (lf 104465886920854) (lf 104465886920854)) (node (lf 52232909840411) (lf 7896125300132025040954) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7453205258689818394636) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 7379472332187444281368) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1053962166686400552) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1026926274868314176) (lf 7181492323) (lf 7181492323)) (node (lf 3441009) (lf 7674728324857902694426) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9463472261) (lf 112159514787880) (lf 111063828348996) (lf 9463472261)) (node (lf 1333091880732491784) (lf 774704900767809564) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388921925) (lf 8265123224305089069100) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 8486511192379956658252) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302667) (lf 102263642062906) (lf 1302667) (lf 1302667)) (node (lf 62125695672361) (lf 8265042150715703230492) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 1080963973643927606) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162371) (lf 8486529217773582450784) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551422750854) (lf 119855828107354) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816283967642) (lf 100063611633704) (lf 102816283967642) (lf 102816283967642)) (node (lf 999920078253801626) (lf 8043744288718243676218) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457357) (lf 7674737324360576057356) (lf 3457357) (lf 3457357))) (node (node (lf 123705863954589) (lf 8486322012608304431128) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571876035) (lf 7527091331768779194412) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789605) (lf 981890279936835648) (lf 15369789605) (lf 15369789605)) (node (lf 3506553) (lf 7453367399271520305184) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1368199) (lf 864785695783780396) (lf 122059750096976) (lf 1368199)) (node (lf 8633913990596238000266) (lf 7379472334386467536924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793800333) (lf 8855491092258906521644) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 117655797940308) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 1035933474257109003) (lf 5435957257) (lf 5435957257)) (node (lf 1080961229026328720) (lf 1026906483659014172) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 8486529194683838267446) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 87970057289736) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 1053968763756265483) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691372703) (lf 981890277923356712) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195735) (lf 1008908579166224442) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391835) (lf 91269531746326) (lf 3391835) (lf 3391835))) (node (node (lf 8265006124671624773776) (lf 7527136356769936703512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 8264979109117012951084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 8043699260418551283784) (lf 16040911015) (lf 16040911015)) (node (lf 864774695634010119) (lf 1343524) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 221195) (lf 837769595577647158) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 7896026204447548293148) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 7527136373262611120182) (lf 7449731143) (lf 7449731143)) (node (lf 132507057660081) (lf 126451891093588) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237139) (lf 1035937872303685643) (lf 1237139) (lf 1237139)) (node (lf 1466533) (lf 8855446047466539712540) (lf 1466533) (lf 1466533)) (node (lf 1761367) (lf 8412580091001303466042) (lf 1761367) (lf 1761367)) (node (lf 3244315) (lf 5682272791614206427148) (lf 3244315) (lf 3244315))) (node (node (lf 14832378013) (lf 819738698689347608) (lf 14832378013) (lf 14832378013)) (node (lf 12953567408) (lf 117653516222504) (lf 12953567408) (lf 12953567408)) (node (lf 53332689952801) (lf 8486403099391829803072) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506533) (lf 111060741341206) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 8265060162915189489688) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 864785694508711980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8486466154184659615816) (lf 1925227) (lf 1925227)) (node (lf 1080947482513244184) (lf 96768432144426) (lf 1080947482513244184) (lf 1080947482513244184)))))) (node (node (node (node (node (lf 286725) (lf 819740903416971292) (lf 114360618450986) (lf 286725)) (node (lf 55528357404677) (lf 918817894920978456) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120437257) (lf 8265042159511796252716) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 8634085142770878251080) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1400971) (lf 963870384875814966) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 819740902141902876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 8412580088802280210486) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 8486484176279750525014) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 981896878281670732) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 1026906485001322524) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976631495) (lf 7527172404258653405242) (lf 122609976631495) (lf 122609976631495)) (node (lf 3424553) (lf 82472767504396) (lf 3424553) (lf 3424553))) (node (node (lf 2214846487) (lf 83568521183256) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 128649974677544) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 7896125303430559924288) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457383) (lf 7305631313796454940698) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 1053928081825431563) (lf 1605700) (lf 1335435)) (node (lf 127005875364007) (lf 8486511163792654336024) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 1035922479140995116) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 8412679180088710447180) (lf 15906726061) (lf 15906726061))) (node (node (lf 7526974222789667537028) (lf 102260219002887) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 7896071240443822080028) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 8412634131997808754742) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 1080981566367072342) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517438318590189256710) (lf 131950455947348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840795) (lf 1053936877918584872) (lf 3959840795) (lf 3959840795)) (node (lf 12765570287405265141786) (lf 8633995063081749282874) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211591) (lf 91268860657676) (lf 3211591) (lf 3211591))) (node (node (lf 14966841503) (lf 8486276976612030644248) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150531) (lf 1035953265466703912) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772475619) (lf 8043744292016778559552) (lf 15772475619) (lf 15772475619)) (node (lf 3391859) (lf 111061009776666) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 119855827861544) (lf 111063962566726) (lf 13221601413)) (node (lf 129204361732267) (lf 85767544438812) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 981879284820557868) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194347) (lf 8855464088253328293964) (lf 16175194347) (lf 16175194347))) (node (node (lf 1695879) (lf 105558753935367) (lf 1695879) (lf 1695879)) (node (lf 62126769446929) (lf 918820091528314908) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178579089) (lf 8486466144289054965814) (lf 132505178579089) (lf 132505178579089)) (node (lf 3318163) (lf 1053965466160939104) (lf 3318163) (lf 3318163))) (node (node (lf 10805780631) (lf 1053965467167572064) (lf 10805780631) (lf 10805780631)) (node (lf 532509) (lf 963872580610506792) (lf 532509) (lf 532509)) (node (lf 14832853149) (lf 8855401027962940342330) (lf 14832853149) (lf 14832853149)) (node (lf 3375445) (lf 7674539171474529533974) (lf 3375445) (lf 3375445))) (node (node (lf 123705863938201) (lf 7379535382582227583000) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840311429) (lf 8412535047308448284716) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062975421309026468) (lf 8634103152771341254720) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3383707) (lf 7674755349754201849888) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79790579942186610048679940) (lf 94567328809004) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 8264916049926136627228) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 7527109351664846848054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317723713584) (lf 1026943867054456916) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805715085) (lf 1080969473014235200) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 8043744272225569259548) (lf 3691405347) (lf 3691405347)) (node (lf 6107586627) (lf 8855473083357955145782) (lf 6107586627) (lf 6107586627)) (node (lf 3260687) (lf 91268592222216) (lf 3260687) (lf 3260687))) (node (node (lf 8043618171440365453450) (lf 131950456012912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325111) (lf 918844280247222312) (lf 12819325111) (lf 12819325111)) (node (lf 15101321423) (lf 8634112156672061128762) (lf 15101321423) (lf 15101321423)) (node (lf 3211615) (lf 96767089967126) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 8633941001194523066392) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 837764096744439852) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 918844283200045128) (lf 131407143297191) (lf 131407143297191)) (node (lf 918817896196046872) (lf 93469628776486) (lf 918817896196046872) (lf 918817896196046872))))) (node (node (node (node (lf 548883) (lf 900805696709787676) (lf 1441840) (lf 548883)) (node (lf 11611185285) (lf 1080947480969510936) (lf 11611185285) (lf 11611185285)) (node (lf 13490512009) (lf 918828887621337132) (lf 13490512009) (lf 13490512009)) (node (lf 131407411962059) (lf 1026930674257133640) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 1026920779927552054) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 837755298235498524) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 7527172402059630149686) (lf 14966972615) (lf 14966972615)) (node (lf 1666396739890462770) (lf 8412724221582542372950) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1253523) (lf 1035940071326973963) (lf 1253523) (lf 1253523)) (node (lf 11437512784544503480342) (lf 8855491083462813499420) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060220809414) (lf 8265042167208377647162) (lf 122060220809414) (lf 122060220809414)) (node (lf 3309867) (lf 7674521151578461880332) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 1026904284635398168) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 1008923970718318632) (lf 6644359235) (lf 6644359235)) (node (lf 123709958095008) (lf 8486421113790339317824) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457387) (lf 7305676349792728727578) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 94567328481320) (lf 1654858) (lf 1597603)) (node (lf 1035927981531652230) (lf 8486529178191163850776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 8043744281021662281772) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676941) (lf 8265123241897275113548) (lf 15906676941) (lf 15906676941))) (node (node (lf 647215) (lf 1008908580172857402) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 8633941003393546321948) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 918834387595395126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1933532) (lf 8486529214475047567450) (lf 1933532) (lf 1933532))) (node (node (lf 100615985504407) (lf 9329115220) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911276715) (lf 864791188308672552) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 981886979388637242) (lf 121510733373595) (lf 121510733373595)) (node (lf 3342663) (lf 96766418878476) (lf 3342663) (lf 3342663))) (node (node (lf 53328528777241) (lf 7084369463003828371480) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 1053968763756265512) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 8634040102376557953088) (lf 15772442787) (lf 15772442787)) (node (lf 3539315) (lf 91270202834976) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1105927) (lf 9060679720) (lf 8191291226307494019142) (lf 1105927)) (node (lf 102816082649251) (lf 1035913683047612444) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323595) (lf 1008900882584829996) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192058063) (lf 1035940072535146572) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600842271574581133446) (lf 963875882433953856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 8486421093999130017820) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 8412697182392592056374) (lf 132506252353681) (lf 132506252353681)) (node (lf 3514795) (lf 1053967665184194660) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1035953265466703883) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 1035930175722176552) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008927827197264028) (lf 8486484160886587736122) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3490133) (lf 7674566193072293806102) (lf 3490133) (lf 3490133))) (node (node (lf 106113677861009) (lf 8043618169236979400728) (lf 106113677861009) (lf 106113677861009)) (node (lf 1026930679425286276) (lf 819749698234925100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219142) (lf 8855473088855513284672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 123154362793995) (lf 7453232293481722200100) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 684626317392527492) (lf 1008900883591462956) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288703013) (lf 8855211860285916020764) (lf 3288703013) (lf 3288703013)) (node (lf 5436465223) (lf 8264979114614571089974) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107217) (lf 123153356161108) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11879456905) (lf 918844284475113544) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 8855401011470265925660) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 1080963974181027894) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 1114120) (lf 3227927) (lf 3227927))) (node (node (lf 2214830107) (lf 7379400274593406222360) (lf 2214830107) (lf 2214830107)) (node (lf 12819292319) (lf 963882476215304232) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099679) (lf 1053944575440011322) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440993) (lf 7453367393773962166294) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 900803493995544600) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 7896071249239915102252) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175128777) (lf 1026930672914825288) (lf 16175128777) (lf 16175128777)) (node (lf 963853892201398296) (lf 111061815083046) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 1138821) (lf 85770967351324) (lf 7674755358550294872112) (lf 1138821)) (node (lf 1368103) (lf 963853891194765336) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8486421102795223040044) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 981896874993287244) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95117487743109) (lf 1053942375476805643) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 8412553052910864777244) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 8412616117599299239990) (lf 1712209) (lf 1712209)) (node (lf 15168323762) (lf 8634103164865969160278) (lf 15168323762) (lf 15168323762))) (node (node (lf 1286277) (lf 123151745449995) (lf 1286277) (lf 1286277)) (node (lf 104465887019174) (lf 837764092583575592) (lf 104465887019174) (lf 104465887019174)) (node (lf 999917328870719638) (lf 8855337977568157040698) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522871) (lf 7674539165976971395084) (lf 3522871) (lf 3522871))) (node (node (lf 10805829783) (lf 6715389545532692463640) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 117655797940264) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 963875879145603136) (lf 1859683) (lf 1859683)) (node (lf 3309935) (lf 96767358402586) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630585349) (lf 105562176487464) (lf 1949806) (lf 4630585349)) (node (lf 26940786647049) (lf 1035911485232824344) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058123378647646346) (lf 8634040091381441675308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 8855419052257054507084) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 1053944576715079738) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 900805693018800156) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 1026920777310175286) (lf 123709085573321) (lf 123709085573321)) (node (lf 1818814) (lf 1035947769116541018) (lf 1818814) (lf 1818814))) (node (node (lf 7895918115861830975622) (lf 117656804851798) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466155454634) (lf 981884780365135912) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410684874907) (lf 1053944574500307002) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244363) (lf 114358605185036) (lf 3244363) (lf 3244363))) (node (node (lf 87045020344130017658339344) (lf 7896026202248525037592) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926090784102505085681668) (lf 6863008545114027376684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542244) (lf 8412697187890150195264) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424633) (lf 96767761055776) (lf 3424633) (lf 3424633)))) (node (node (node (lf 581639) (lf 864785690750451719) (lf 8191291228506517274698) (lf 581639)) (node (lf 6862972516324592599178) (lf 6715389547731715719196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 8634112148975479734316) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943823) (lf 1026938369496236116) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473613) (lf 1026926277217255488) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 963856087936303132) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906966672) (lf 8412724203990356328502) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227913) (lf 1080992561483350122) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 1080989264223535204) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405471) (lf 918839882200645672) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034719) (lf 8412724206189379584058) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473751) (lf 6272631657866327261206) (lf 3473751) (lf 3473751))) (node (node (lf 7084274890716363292816) (lf 8855274908481676066840) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630687899719) (lf 837764094328520748) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 1080969471739166784) (lf 15504007367) (lf 15504007367)) (node (lf 83572212170776) (lf 96768029491236) (lf 83572212170776) (lf 83572212170776)))) (node (node (node (lf 900803498022609030) (lf 1080958477897957420) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292645) (lf 7379517370382741323804) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8855274924974350483510) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 125352379449428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 981894678989979720) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 8634058096983858167836) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647172) (lf 7896071256936496496698) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490073) (lf 114358336749576) (lf 3490073) (lf 3490073))) (node (node (lf 14832345243) (lf 8633778871607937433624) (lf 14832345243) (lf 14832345243)) (node (lf 1441187619047604256) (lf 1035940071326973992) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967038111) (lf 7896107289032050409536) (lf 14967038111) (lf 14967038111)) (node (lf 3391845) (lf 7674737329858134196246) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 8855337958876459368472) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 8486367059599694495788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15436906696) (lf 109959216529480) (lf 15436906696) (lf 15436906696)) (node (lf 1026904287253135384) (lf 108862791794726) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1204359) (lf 981870490002604060) (lf 130853695766576) (lf 1204359)) (node (lf 56628540137507) (lf 8634058094784834912280) (lf 56628540137507) (lf 56628540137507)) (node (lf 113813212455107) (lf 963864884029325356) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071985919098699946) (lf 1080976068271833164) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479093893) (lf 100064618807350) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 837755300651417628) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 918834385179476022) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 8855473100950141190230) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 126450682986507) (lf 30238650343447) (lf 30238650343447)) (node (lf 855784546461073558) (lf 94563637493800) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224275530) (lf 8043699252721969889338) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522881) (lf 7674566187574735667212) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 7527046284777389129752) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 119854821228584) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1035933474257272896) (lf 15504023779) (lf 15504023779)) (node (lf 3457393) (lf 7453376403172240179226) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122437) (lf 9060384808) (lf 114362363281476) (lf 1122437)) (node (lf 1400875) (lf 819740897712603164) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 8412697176895033917484) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 8634085144969901506636) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 102263910498362) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 8412616103305648078876) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 100063611879478) (lf 132505178579145) (lf 132505178579145)) (node (lf 3187075) (lf 8634103170363527299168) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 1026943869403299936) (lf 1253401) (lf 1253401)) (node (lf 532539) (lf 864793387331960872) (lf 532539) (lf 532539)) (node (lf 990912328639266970) (lf 8265105217603160948794) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490125) (lf 8191264172823892541452) (lf 3490125) (lf 3490125))) (node (node (lf 106113677910169) (lf 8633895965198249279512) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840311491) (lf 819749695819005996) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676933) (lf 8412724209487914467392) (lf 15906676933) (lf 15906676933)) (node (lf 3539321) (lf 7674728328156437577760) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1630343) (lf 900814492534374444) (lf 130855843250256) (lf 1630343)) (node (lf 8633913991695749628042) (lf 7527046286976412385308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132676) (lf 1053936878858616876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855513644349823500462) (lf 1008926169741606996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288604689) (lf 1053947874981527616) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880016) (lf 1035913683047972892) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5839167571) (lf 8634103147273783115830) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 6272631650169745866760) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 1080990361923141643) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575607) (lf 1026926274868150312) (lf 12953575607) (lf 12953575607)) (node (lf 15101321435) (lf 8486529196882861523002) (lf 15101321435) (lf 15101321435)) (node (lf 3440987) (lf 6494019608349008805910) (lf 3440987) (lf 3440987))) (node (node (lf 8265006124671624741008) (lf 864774696976515096) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217821735768226848774) (lf 8412553061706957799468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15503777959) (lf 8265060189303468556360) (lf 15503777959) (lf 15503777959)) (node (lf 864774695634010123) (lf 130852890460196) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 352267) (lf 864791193073483830) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 8043600157037493141532) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 864791189650931766) (lf 7449862223) (lf 7449862223)) (node (lf 16174948529) (lf 1080992560946430036) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269907) (lf 109960223457352) (lf 1269907) (lf 1269907)) (node (lf 1458340) (lf 1008892086491807772) (lf 1458340) (lf 1458340)) (node (lf 52232641372183) (lf 8486367067296275890234) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 5903633720499123699724) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682637) (lf 837753097467265048) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953567392) (lf 119852807913512) (lf 12953567392) (lf 12953567392)) (node (lf 193520556818512) (lf 8633977051981774651456) (lf 193520556818512) (lf 193520556818512)) (node (lf 3539301) (lf 114359276273686) (lf 3539301) (lf 3539301))) (node (node (lf 55528088969251) (lf 8412634115505134338072) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646665) (lf 7527172396562072010796) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 963880279473832008) (lf 61030076604459) (lf 61030076604459)) (node (lf 83571944390680) (lf 1392682) (lf 83571944390680) (lf 83571944390680)))))) (node (node (node (node (node (lf 548869) (lf 837755301926486044) (lf 122057199960106) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1008889885857841176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477224663142154248) (lf 8412616112101741101100) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131407546245323) (lf 1008916275747618888) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1663115) (lf 981884783385329718) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 7084387479601361141788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 8633941017687197483062) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 8634058128869695373398) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1008918475777507404) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 8634112140179386712092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631447) (lf 900822185693216826) (lf 122609976631447) (lf 122609976631447)) (node (lf 3457321) (lf 7231799293808627335180) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 963853888912687128) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 131948912214056) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 8043699256020504772672) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359083) (lf 8191075029336124031002) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 1080949681804935196) (lf 114362497499206) (lf 1597579)) (node (lf 819750800901554310) (lf 8634085116382599184408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 1053936877918912556) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177957) (lf 8486466156383682871372) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 102263910203450) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8043645193033766928412) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 8486421108292781178934) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 8412724223781565628506) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279848181766) (lf 131948912214027) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959775259) (lf 1080958476085461032) (lf 3959775259) (lf 3959775259)) (node (lf 122610379350227) (lf 8855355991966666555450) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227975) (lf 7453232280287582666764) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 8633850929201975492632) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 1053967664244621352) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 8265105220901695832128) (lf 15504007363) (lf 15504007363)) (node (lf 3424627) (lf 114359544709146) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1351813) (lf 123154362794024) (lf 8191264204709729747014) (lf 1351813)) (node (lf 102815948431523) (lf 963856087935942684) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 8412724198492798189612) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090831) (lf 1026932873280389196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433759) (lf 105562176651328) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 7896125283639350624284) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353737) (lf 8634040096878999814198) (lf 132506252353737) (lf 132506252353737)) (node (lf 3326211) (lf 1080987063925211232) (lf 3326211) (lf 3326211))) (node (node (lf 10268893321) (lf 1080987064931844192) (lf 10268893321) (lf 10268893321)) (node (lf 368669) (lf 981886979388424232) (lf 368669) (lf 368669)) (node (lf 15101305037) (lf 963872582892437562) (lf 15101305037) (lf 15101305037)) (node (lf 3391829) (lf 84672461881366) (lf 3391829) (lf 3391829))) (node (node (lf 106113677893777) (lf 7527109335172172431384) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026932878649893058) (lf 8486322023603420708908) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 8855464081656258527296) (lf 1892455) (lf 1892455)) (node (lf 83571943604235) (lf 114359947362336) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 79791760533807327459983364) (lf 963864887317676076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251173) (lf 8412490002516081475612) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898083468) (lf 837769591886659638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792661942320) (lf 1035951066443415636) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456909) (lf 105562176946240) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 8412679153700431380508) (lf 3691405331) (lf 3691405331)) (node (lf 6107586579) (lf 1035927977907241014) (lf 6107586579) (lf 6107586579)) (node (lf 3293455) (lf 93467615510536) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 131950724448368) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 109956800512040) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 8855473085556978401338) (lf 15101321375) (lf 15101321375)) (node (lf 3318163) (lf 1228822) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 8855301930079440338968) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 7379562415175108132908) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 963880277192114248) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 83571944095768) (lf 96768163708966) (lf 83571944095768) (lf 83571944095768))))) (node (node (node (node (lf 548899) (lf 918820090991050763) (lf 107763951239216) (lf 548899)) (node (lf 15369347237) (lf 83570937462808) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 7896125292435443646508) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962027) (lf 1053952272021405768) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000833945388945089052676) (lf 1035927976698888203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 7896044218846057807900) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 900819986669961270) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 8634085150467459645526) (lf 1859795) (lf 1859795))) (node (node (lf 1286291) (lf 112159246712908) (lf 1286291) (lf 1286291)) (node (lf 105015642841255) (lf 1053928082765594652) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060220809366) (lf 8412616119798322495546) (lf 122060220809366) (lf 122060220809366)) (node (lf 3178801) (lf 82472767504396) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 1035911484024356888) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 1026938369496236072) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714698912) (lf 8633995066380284166208) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506539) (lf 7453250302382673575962) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266664) (lf 1704016) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 8634103130781108699160) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 8265105209906579554348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 8412697194487219961932) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 1026922978950807610) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 8855301932278463594524) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 963870381587464246) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040845503) (lf 8634103167064992415834) (lf 16040845503) (lf 16040845503))) (node (node (lf 118209782161559) (lf 1035945568885194763) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276699) (lf 918834384642424872) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1008908577555513402) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408201) (lf 96766418878476) (lf 3408201) (lf 3408201))) (node (node (lf 53330676293661) (lf 7379517368183718068248) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 126451891093544) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 8855401031261475225664) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 96767761055776) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 819749699509993516) (lf 122059079008326) (lf 73735)) (node (lf 129204361715875) (lf 1053928081825529884) (lf 129204361715875) (lf 129204361715875)) (node (lf 121509793849541) (lf 8486529189186280128556) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 1053954471044661324) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 981890280943468608) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 8633995046589074866204) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966728) (lf 8634058111277509328950) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3547567) (lf 1080989262948466788) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1053967664244621319) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 1053944574500093992) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 8634058113476532584506) (lf 1826911) (lf 1826911)) (node (lf 3539285) (lf 87970996813846) (lf 3539285) (lf 3539285))) (node (node (lf 123705863905425) (lf 8264979098121896673304) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026932878448541828) (lf 7084387488397454164012) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219110) (lf 1035933475465379904) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 126452897726475) (lf 91270471270436) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 7379382255801213173892) (lf 1035922479140667399) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 774704905868115996) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8412553067204515938358) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 1035953265466703956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14026940553) (lf 109960223162440) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 963856090218020892) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 7379562422871689527354) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 104462731952136) (lf 3277079) (lf 3277079))) (node (node (lf 10805813403) (lf 7895909108658213191704) (lf 10805813403) (lf 10805813403)) (node (lf 7084410014100092207262) (lf 981896874993221672) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070927) (lf 1080966173204283450) (lf 14967070927) (lf 14967070927)) (node (lf 3490145) (lf 7674728322658879438870) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 7896107267041817853976) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8043645201829859950636) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175112393) (lf 1035937872303784008) (lf 16175112393) (lf 16175112393)) (node (lf 981868290710913048) (lf 114360350015526) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1204357) (lf 85771235786780) (lf 111062486171696) (lf 1204357)) (node (lf 30239321546787) (lf 8265123213309972791320) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979623499) (lf 8633995055385167888428) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 1008918473160163404) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 95118293082253) (lf 1053942377691824182) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 8486340029205837201436) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434573) (lf 8633977046484216512566) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147495) (lf 8855464093750886432854) (lf 8121147495) (lf 8121147495))) (node (node (lf 85772108710020) (lf 123154631229524) (lf 85772108710020) (lf 85772108710020)) (node (lf 104465887019158) (lf 864785690750451752) (lf 104465887019158) (lf 104465887019158)) (node (lf 1794139) (lf 900822188109135930) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 8191048000041778364428) (lf 3506491) (lf 3506491))) (node (node (lf 12819112095) (lf 6862963498122637312024) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1008926169741606952) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 981890277923520576) (lf 6913040483) (lf 6913040483)) (node (lf 3342703) (lf 1261594) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630618117) (lf 105562444922920) (lf 7674737355146901635140) (lf 4630618117)) (node (lf 1333091880732508196) (lf 1053925883742339096) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8634058124478159274122) (lf 8855401020266358947884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 981896877006602316) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 1080966174210916410) (lf 1433745) (lf 1433745)) (node (lf 62125695688745) (lf 7896107269240841109532) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595529) (lf 1035927976699134006) (lf 132505178595529) (lf 132505178595529)) (node (lf 15973728446) (lf 1053962167626055770) (lf 15973728446) (lf 15973728446))) (node (node (lf 7896026202252887867526) (lf 117657073287254) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 104466155454618) (lf 1026920777309929512) (lf 104466155454618) (lf 104466155454618)) (node (lf 999920078253867210) (lf 1080966172667183162) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3342667) (lf 1146892) (lf 3342667) (lf 3342667))) (node (node (lf 88521357631641) (lf 8264961083723387158552) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681079912863791333380) (lf 7084369473998944649260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 8634058116775067467840) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 108862389141536) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122439) (lf 864785695515344940) (lf 122059347443786) (lf 1122439)) (node (lf 8633859947400709554314) (lf 6862963500321660567580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 8855473077860397006892) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943791) (lf 1053959967663112276) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 1026926277485690944) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 981870486714220572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8855446076609906933904) (lf 8634085132875273601078) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293449) (lf 76974940848136) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 125353386246244) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 105558753935400) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001951) (lf 8486511182484352008250) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490135) (lf 6493992586751244533782) (lf 3490135) (lf 3490135))) (node (node (lf 8264866511433774596240) (lf 837753101628162072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 56630687948871) (lf 7896044227642150830124) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007335) (lf 918844280784126024) (lf 15504007335) (lf 15504007335)) (node (lf 819738704125280280) (lf 96768029491236) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1138699) (lf 94567060668460) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 7527091322972686172188) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 837769594302578742) (lf 7449731147) (lf 7449731147)) (node (lf 16175177937) (lf 1053968763756265556) (lf 16175177937) (lf 16175177937))) (node (node (lf 7674638256168252833928) (lf 1008916276754251848) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 981870488727535644) (lf 12550824099) (lf 12550824099)) (node (lf 22817710162) (lf 8043645209526441345082) (lf 22817710162) (lf 22817710162)) (node (lf 3522841) (lf 122054918258696) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230797) (lf 8855139800492854706200) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691323553) (lf 1053954470104891432) (lf 106115691323553) (lf 106115691323553)) (node (lf 8265145767599913156766) (lf 8043681241621995257920) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424613) (lf 108861718052886) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 900803496411463704) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 8633941012189639344172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16108011720) (lf 8265105225299742343240) (lf 16108011720) (lf 16108011720)) (node (lf 1035911486239457304) (lf 114360350015526) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1335431) (lf 1026906483658555399) (lf 1556542) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 8855419023669752184856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 981879282807242796) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177963) (lf 112158239785036) (lf 16175177963) (lf 16175177963))) (node (node (lf 112711552835717) (lf 100064887242806) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 7379562406379015110684) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 7896125297933001785398) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 1035945570093285462) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836387863) (lf 128649974677515) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 963864884028997672) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 8265060181606887161914) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 87970325725196) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 774702704428941336) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1026943867054456872) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 1053947873035190336) (lf 15772459235) (lf 15772459235)) (node (lf 3482023) (lf 108861986488346) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 9328820264) (lf 122058944790596) (lf 11074084997)) (node (lf 58827831877675) (lf 837755296490520604) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 8486484153190006341676) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143398363182) (lf 1008918474770874444) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695883) (lf 900825487650652224) (lf 1695883) (lf 1695883)) (node (lf 35737416572945) (lf 8486403079600620503068) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724066449) (lf 8043744286519220420662) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 8855464099248444571744) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 1026943869671735392) (lf 18143619768329) (lf 18143619768329)) (node (lf 483373) (lf 900822184887795752) (lf 483373) (lf 483373)) (node (lf 999919527894007962) (lf 8412679170193105797178) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178833) (lf 114358605185036) (lf 3178833) (lf 3178833))) (node (node (lf 123705863954585) (lf 8855256894083166552088) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840344261) (lf 7896026213243641315372) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 8634085138372831739968) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 107762877497376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 900814492802809900) (lf 130856782774366) (lf 1122313)) (node (lf 1417261) (lf 774704903452196892) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1080958476622889004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 1026940568519524436) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 1053947873035026443) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564863632) (lf 1053928081825890332) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6107603027) (lf 8855464076158700388406) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 90169080578056) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 126452897874022) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 1035933474257109032) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195679) (lf 8634103149472806371386) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473755) (lf 93468555034646) (lf 3473755) (lf 3473755))) (node (node (lf 8265006124671490523280) (lf 7896071238244798824472) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 113812943986883) (lf 8486340038001930223660) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526599) (lf 8412634141893413404744) (lf 131407143526599) (lf 131407143526599)) (node (lf 900803497418096664) (lf 107763145932836) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 614411) (lf 900819990092513334) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8412535038512355262492) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 7896071254737473241142) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 128650914381908) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1466515) (lf 112155823800327) (lf 1466515) (lf 1466515)) (node (lf 1499191) (lf 8486529180390187106332) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 8633941019886220738618) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3309861) (lf 6051207673089068548108) (lf 3309861) (lf 3309861))) (node (node (lf 14832345229) (lf 864774695634141208) (lf 14832345229) (lf 14832345229)) (node (lf 106115624206496) (lf 123151745450024) (lf 106115624206496) (lf 106115624206496)) (node (lf 193520556818464) (lf 8855337980866691924032) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359079) (lf 8781587010278994346006) (lf 3359079) (lf 3359079))) (node (node (lf 55528357404707) (lf 8486421091800106762264) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453701) (lf 900814489111822380) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 8265123239698251857992) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 83572212826136) (lf 107763548586026) (lf 83572212826136) (lf 83572212826136)))))) (node (node (node (node (node (lf 155659) (lf 864776899690758172) (lf 108863462883376) (lf 155659)) (node (lf 11611185315) (lf 1026904284635758616) (lf 11611185315) (lf 11611185315)) (node (lf 1477224663142137864) (lf 8633977040986658373676) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407546245291) (lf 8486529204579442917448) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 7379535384781250838556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 8855301946572114755638) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 8855419057754612645974) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1026932874287022156) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8855473069064303984668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211661586583) (lf 7896107285733515526202) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522857) (lf 7305586270103599759372) (lf 3522857) (lf 3522857))) (node (node (lf 2080595991) (lf 981868287690604568) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 8053751848) (lf 5570601027) (lf 5570601027)) (node (lf 123709890896033) (lf 8265060184905422045248) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391851) (lf 8781370839695903424538) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 85770967646236) (lf 1622086) (lf 1335443)) (node (lf 1035923583015338118) (lf 8855446045267516456984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439491) (lf 1080958476085788716) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177933) (lf 8855401037858544992332) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980775231620) (lf 963872583899070522) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 8412580074508629049372) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 8633995060882726027318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3080313) (lf 8855446081551400173658) (lf 3080313) (lf 3080313))) (node (node (lf 84023517546408279781031942) (lf 131950724382804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 94566053412904) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350219) (lf 918836586618650682) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260743) (lf 7453250294686092181516) (lf 3260743) (lf 3260743))) (node (node (lf 35736342749209) (lf 8855211858086892765208) (lf 35736342749209) (lf 35736342749209)) (node (lf 46734412161093) (lf 1080989262411497512) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 8412679173491640680512) (lf 15504007331) (lf 15504007331)) (node (lf 3473779) (lf 122056126218266) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1613957) (lf 125353654517800) (lf 8781560015069509140550) (lf 1613957)) (node (lf 129204227498147) (lf 981870486713860124) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 8486511174787770613804) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192090799) (lf 8634112166567665778764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695903) (lf 105558753935371) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 8043699236229295472668) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 8855401025763917086774) (lf 123709085524113) (lf 123709085524113)) (node (lf 3350935) (lf 1035953266674679908) (lf 3350935) (lf 3350935))) (node (node (lf 10805780617) (lf 123154362990688) (lf 10805780617) (lf 10805780617)) (node (lf 1564735) (lf 1008908577555300392) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 8265123232001670463546) (lf 15101304989) (lf 15101304989)) (node (lf 3424597) (lf 8781343815899115896854) (lf 3424597) (lf 3424597))) (node (node (lf 123705863938193) (lf 837753099212242968) (lf 123705863938193) (lf 123705863938193)) (node (lf 918844288368394372) (lf 8633895976193365557292) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808365639) (lf 1026926276210622528) (lf 61029808365639) (lf 61029808365639)) (node (lf 9060024331) (lf 8191291205416773091360) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 79791760605864921497911300) (lf 981879285827190828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 8486276978811053899804) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7896044233139708969014) (lf 1695823) (lf 1695823)) (node (lf 202317723467824) (lf 1053965465221333076) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940557) (lf 105562445381696) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 8486466129995403804700) (lf 1499315) (lf 1499315)) (node (lf 14698602707) (lf 8855491097756464660534) (lf 14698602707) (lf 14698602707)) (node (lf 3326223) (lf 96766150443016) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 6346382606463792283672) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 1026930672914726952) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099727) (lf 1035930176930496570) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375457) (lf 130851950936086) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 864774699392434200) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 7527136367765052981292) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175128805) (lf 981894675970031688) (lf 16175128805) (lf 16175128805)) (node (lf 83568521052171) (lf 96768163708966) (lf 83568521052171) (lf 83568521052171))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918820095219302428) (lf 7674737344151785357360) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 8265105198911463276568) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 8043699245025388494892) (lf 14027399305) (lf 14027399305)) (node (lf 131407411765419) (lf 1080973869785677896) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 1053942375476805639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 8043618171436002656284) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 7896107283534492270646) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1008923972329013334) (lf 1859763) (lf 1859763))) (node (node (lf 1286297) (lf 112159515148364) (lf 1286297) (lf 1286297)) (node (lf 105015642841239) (lf 1080949680529866780) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211594469526) (lf 8486403096093294919738) (lf 118211594469526) (lf 118211594469526)) (node (lf 3359031) (lf 7305604284502109274124) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 1053925882802274328) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1053959967663112232) (lf 13624713411) (lf 13624713411)) (node (lf 123709957996704) (lf 8855355995265201438784) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244399) (lf 93468823470106) (lf 3244399) (lf 3244399)))) (node (node (node (lf 872488965) (lf 100064886702120) (lf 130855843250256) (lf 872488965)) (node (lf 22542605918217) (lf 8855464059666025971736) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 8412679162496524402732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 8486484170782192386124) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 1035930175722176523) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 864776898415689756) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 981884780365381686) (lf 123709085573325) (lf 123709085573325)) (node (lf 1949918) (lf 8855464095949909688410) (lf 1949918) (lf 1949918))) (node (node (lf 118209782145171) (lf 1080981567373705302) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 100061195714600) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1026922976333430842) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457353) (lf 107761535320076) (lf 3457353) (lf 3457353))) (node (node (lf 53328528744465) (lf 7527091320773662916632) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505150469) (lf 128650914381864) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 963875881427320896) (lf 1876069) (lf 1876069)) (node (lf 3375481) (lf 7305703374689027883040) (lf 3375481) (lf 3375481)))) (node (node (node (lf 188423) (lf 837764092583575559) (lf 130855172161606) (lf 188423)) (node (lf 129205167055019) (lf 1080949679992406044) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 8634103141776224976940) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 1080976068808933452) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 981890281211904064) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 8855355975473992138780) (lf 132504104607917) (lf 132504104607917)) (node (lf 8265082710607389065360) (lf 8855419040162426601526) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 1053968764695822438) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 1053967664244621323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 1080966172666970152) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034775) (lf 8855419042361449857082) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359063) (lf 8191075027137100775446) (lf 3359063) (lf 3359063))) (node (node (lf 123708011454617) (lf 8412553050711841521688) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026932878649892996) (lf 7379535393577343860780) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13208400238163494748198) (lf 8855491103254022799424) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 702645113813434392) (lf 93469494558756) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 900799099506311300) (lf 1035922479140667403) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288702989) (lf 6863008536317934354460) (lf 3288702989) (lf 3288702989)) (node (lf 7449747535) (lf 8486340043499488362550) (lf 7449747535) (lf 7449747535)) (node (lf 16175194321) (lf 1053967664244621396) (lf 16175194321) (lf 16175194321))) (node (node (lf 11879587985) (lf 109960491597896) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 8412697168098940895260) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 7527136375461634375738) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 107761266884616) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 8264843990133075312664) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 1008918473160097832) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 7527172407557188288576) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 107762206408726) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 8265042148516679974936) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 8265006130714777223212) (lf 127008023109831) (lf 127008023109831)) (node (lf 131956832239816) (lf 1053952271081701448) (lf 131956832239816) (lf 131956832239816)) (node (lf 1008889888743620632) (lf 1359910) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 1335429) (lf 963856091224653852) (lf 114361021104176) (lf 1335429)) (node (lf 30239724216359) (lf 8412697165899917639704) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 8855355984270085161004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 1026932871938080844) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112710479126669) (lf 1080963975187660854) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 8633913981795782049820) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 8855337975369133785142) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 1026938370838528086) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 125353386082388) (lf 1237015) (lf 1237015)) (node (lf 100617260679318) (lf 900814488306286632) (lf 100617260679318) (lf 100617260679318)) (node (lf 52232909905995) (lf 918836584202731578) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522875) (lf 7231844329804901122060) (lf 3522875) (lf 3522875))) (node (node (lf 14966595743) (lf 7084324427007554584600) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1026940568519524392) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 1008911876090396736) (lf 7181475939) (lf 7181475939)) (node (lf 3408241) (lf 7305793443383040573466) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 109960223064104) (lf 108864805060676) (lf 4630814725)) (node (lf 1333088032240467976) (lf 1080947481506611224) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 963864886311043116) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 8412724216084984234060) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695889) (lf 1080966174479351866) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 8043681221830785957916) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353743) (lf 1053942375477051446) (lf 132506252353743) (lf 132506252353743)) (node (lf 15973728446) (lf 1080983765390327898) (lf 15973728446) (lf 15973728446))) (node (node (lf 7896026205551489900678) (lf 1035947767908483083) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104466155389082) (lf 1053942375476805672) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253867162) (lf 102262635135034) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391821) (lf 107761535320076) (lf 3391821) (lf 3391821))) (node (node (lf 106113677910173) (lf 8412535036313332006936) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342723) (lf 7379517379178834346028) (lf 112713432342723) (lf 112713432342723)) (node (lf 195719848296484) (lf 8855419045659984740416) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473785) (lf 1310752) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1237127) (lf 864785690750451723) (lf 130855440597066) (lf 1237127)) (node (lf 8633913991695816810634) (lf 7084324429206577840156) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323533) (lf 1035922480349102124) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1080981565829988436) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473609) (lf 1035933476472012864) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880044) (lf 1008892084881096732) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8855446076609772716176) (lf 1008906380142968886) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178765) (lf 82472499068936) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 125353654681700) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 963875879145439272) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393488019486) (lf 8634085135074296856634) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359067) (lf 90170020102166) (lf 3359067) (lf 3359067))) (node (node (lf 8265006124671624773784) (lf 7379562404179991855128) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98530627489893313900199942) (lf 8043618180232095678508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 7896125307828606435400) (lf 16040911047) (lf 16040911047)) (node (lf 837753102634795032) (lf 111061680865316) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 106507) (lf 94567329103916) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 819740899725983772) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 7379562420672666271798) (lf 6375989319) (lf 6375989319)) (node (lf 16175177905) (lf 1080990361923141716) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8412724189696705167388) (lf 12550824083) (lf 12550824083)) (node (lf 22817710148) (lf 8265006138411358617658) (lf 22817710148) (lf 22817710148)) (node (lf 3195163) (lf 130851011411976) (lf 3195163) (lf 3195163))) (node (node (lf 10805813389) (lf 774702701744554008) (lf 10805813389) (lf 10805813389)) (node (lf 106115624206496) (lf 112158239719464) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 8412616123096857378880) (lf 1843297) (lf 1843297)) (node (lf 3457381) (lf 7674755344256643710998) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 918817892505059352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 8855301941074556616748) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16107995336) (lf 8412679177889687191624) (lf 16107995336) (lf 16107995336)) (node (lf 1053925885017407512) (lf 96768432144426) (lf 1053925885017407512) (lf 1053925885017407512))))) (node (node (node (node (lf 1597575) (lf 1026906483658555403) (lf 111063828348996) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 981868289704280088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 1008900880974118956) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726117) (lf 8043744298613848326220) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552966797) (lf 900822189384204346) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 7527136358968959959068) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 8043699250522946633782) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 8855491115348650704982) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 128652189450324) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341803) (lf 981879282806915112) (lf 4228341803) (lf 4228341803)) (node (lf 1558297154224209946) (lf 8412634134196832010298) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178821) (lf 90169349013516) (lf 3178821) (lf 3178821))) (node (node (lf 12819095703) (lf 8043555118842196099096) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1053965465221333032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 1080969471202066496) (lf 15369789635) (lf 15369789635)) (node (lf 3506545) (lf 8781541976481743814682) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155205) (lf 117656804573224) (lf 130855037943876) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 864776894657396764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 8634058105779951190060) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 8486529206778466173004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 900825487919087680) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 8633977032190565351452) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 8265105215404137693238) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227907) (lf 1026943868396666976) (lf 3227907) (lf 3227907))) (node (node (lf 153933775577110) (lf 1035951068658057312) (lf 153933775577110) (lf 153933775577110)) (node (lf 483357) (lf 918836583665713192) (lf 483357) (lf 483357)) (node (lf 15101305051) (lf 8486466146488078221370) (lf 15101305051) (lf 15101305051)) (node (lf 3211601) (lf 130851279847436) (lf 3211601) (lf 3211601))) (node (node (lf 123708011454623) (lf 819738703118647320) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 8043600165833586163756) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1008911877701107776) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 7674737335355692335136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666164741) (lf 94563637493767) (lf 22541666164741) (lf 22541666164741)) (node (lf 26941055131685) (lf 7895981168451274506268) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 7084387493895012302902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 1080983764853276756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 1053947875249963072) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1080949679992766492) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1026920778652483638) (lf 5704933395) (lf 5704933395)) (node (lf 3211535) (lf 90169080578056) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 128651921129578) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 1053947873035026472) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 8855464078357723643962) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490139) (lf 93468555034646) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 8265006119719660945432) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497987) (lf 8633913990591875072044) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143526567) (lf 8486421118188385828936) (lf 131407143526567) (lf 131407143526567)) (node (lf 900803497686532120) (lf 108862657576996) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1155211) (lf 918834388602028086) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 8633895967397272535068) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 8043645207327418089526) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 131949449314388) (lf 974947) (lf 974947))) (node (node (lf 1728659) (lf 112159246417996) (lf 1728659) (lf 1728659)) (node (lf 30239992635415) (lf 8634103132980131954716) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 8855301948771138011194) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162407) (lf 6272568601973985820684) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084556) (lf 900803493189976088) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953452704) (lf 125351037141032) (lf 12953452704) (lf 12953452704)) (node (lf 193520556703776) (lf 900825486644019264) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408231) (lf 122055857782806) (lf 3408231) (lf 3408231))) (node (node (lf 55528357437477) (lf 8633995044390051610648) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 7896107278036934131756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 8412697192288196706376) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 774704907143184412) (lf 7674737340853250474026) (lf 774704907143184412) (lf 774704907143184412)))))))
set_option maxRecDepth 524288 in
private def p31018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x419a035c05700d51dd63da87a48edf1ed43c047518f6a1d42381c7b50e051bc63da86f08e6f1ed43ba471d8f821cda35fc7ad0d7d1b763de86dc8e371c7438d47178e3a1c5a383c71d0e0d1bd638e86f48edb1dbc3b6475f8ede1d7a3aac76f0ea91d2e3b7874a8e771dbc39d478b8f3a1e2a3c1c79d0f051ce63ce87388e5f1e7439747778f3a1dda362c7c30d891e163e187848efb1f0c3be47198e321e523b2c7650f251bf63b286fc8d7b1efc35e468b8f561a2a3d3c7a90d151e863d3868a8d8b1e84345400f8d8a003a360c6c1001d1afe35f800e8d7b1af4007511781ee013c88b514b81c200e488a512380b2448a866c08321991ae604186b8a18f020c863442d810a10b2053c07f014d029603f80a4844b0164112442f810a10ba219c085086508a602c8228844f0164113422b80b208aa12dc08304b5094e041825284ab020c12a42578106095a841c08321050966041825887e7016c1f9413180ae04c209bc057026d04e602b813880e7015403940a380fe028a050c07f014104d602b81348267015c099406f80aa01ba838c08120e1057e040815e82bb02040ae41638102058a1fac05b07e90fde02d83f687e3016c1f850ab872a42aa84cc03d2131427e076909ea2930abc37f51478c561aaa888c19300ae050c88851458b5200b28a1c6ab0c5608421fcc05b07f1450632186b48e6b1c6439a50bb807a42ea035c03b00d544fe0f28210a27b0f9c28750858106421289dc055007a01ba89cc5eb00dd44de07991358902032a899c4fb1c3d1b0e361808e80d7051403551318cbe12a2885c7210d9d1aee026807d0d76442a897c7230e631efc398512d81060a740654431810a10c2895c2d10195446607781d4815b02b488c8122886b021421a470d8e1a10d2885c469009a0e2420083d88e7b1cf4254470d803e032a10ec21d01591b9e37380ac895715e425546dd8dba02b2162c70d05891e8e3e087a30d15425e0f3828a8dbf003c05686df0d791c2e3b2870a8e57020c88546d38e321caa361c6c3015912ae05684ab212e1b72045c04d019e022c03286d30db544a6270854f0a391e6e02c879a847f01ec11f5127846a449638287b68d8f01fc072827d0d8d448e14f82248e0b1e74382511b816602fc88d512189ba43fa365c6cb0e951e6e14f879aa21f135c2be47598f821d623d9c7b50f651b9637280ac8e8b1f043a25109893e348a394c1c906f91c0607191088dff120c06546d38f5a1b4a036c03b00d91b663df86d88daf1a2c88787708d8f0104050408d830205a4056808d0d871b743de86d68d771cac05686c70dcd001637f87010d761b0c367872900091b8637080ac800b0014033511f815a0f6437087258f5a1c9288ec0f70dc5427e01e909ea23700ec03546e38dc602b2375c7ad0dd5446637587ad0dc11b8e37186ed0241001600283d8a21301fc0bb9108a22f061c090511580aa01aa37bc7bf0ded442e0f3825a8e431ef439046df8f7e1b7a37dc0db0365087610e86e4836706cc056910b0df505860408160a22702cc16a511181f204c2887c7c30f414436041910c843b087436187008f0f1f043c3510d854e095a885c7bd0db9442601f80a0a20f0164155879b83ca0892038c05500e11b26364879a82cb02040b251058c921ac2389c4a321891b363668712a20707bc0f88692a1971524865510184260c1287fc4f50d4b1d2c35286cb8d961ee287ec1ab0af943ee0968316a1f31a5435050f78d360f4c27e50f5a15a00b2879c57d09b643c63b590ef8e8e13d2876c1e700820842387c7c30e1d43ae1f6839ea1d3150435550e7823e0c1a3d2c7a50d154396261867c8e8f1ed43a350e38ac6434a870c0f106fd1bce36586f28e2b1d7c3b78714a1bf1d0c3abc7c30ead437628e868b0eb61ed43d250db89fa43663a1874f8f861d3a86bc335066e0bd412a50d5a1a21a4a869c2d30596032a868c027005216b2867c549012e071c0bf50cd83ea0aa412a50cb838a025c0bf50c98d3e047c27f50c7854e094a35cc2a504a90ece26e84e50766003c38f87bd0d714316350857b09af1ecc3da876a899b133405b84d6a187136c27950c1802a00a41e341e983d2079c19c50bf866a0ce404181e7054e095285ec355066942ee02a80eb00d542e62a281d703aa06541bc5093872a424a85bc085090a0e5421a470d8dfe1ef43864509891606842848574a16b02dc06381d480db0154074814700d91e4639386ed8f221bb2859c5d30d2542c617482faa15f02f4061802ca15b07a40f58692a157016c24283f0a15303fc27850a78a8a1182852c68d0a19428e0a190a181f204520eec54508c9075e0ee80b303ad427e02a840f00dd427631786aaa137120426a509980aa03ac03750978f7a1cf284ac10b040e00b2849c085090a10b22c3c5870d5542462c086aaa11f065c0ea85830d55423627484eb0d220bec845c20f041200b2844c62f210f152435550858552095a841c1ed04a5420620a86008d471a8c2d9907f8f621dce3e08772a0fb18bc83dc5450d5541e6348819903360c5283bc4150a4141d625984c7019541ce34b86a4a0e304240af506f8d321a92836d06d06760d0c54c506d955a0cfc67f506b9b3e0d04613506986860d145fb5067955a0d0453550658576199a831c54f09c2146a830c2190469417e24e84a31c79) (ReplayFast.packedGroup 6 0x40409c51bb89160fda16ec48523750b5e16e80b505ad475e0bc86aaa2d30dfc8b48590a3ab2a2c1a18cf0a3a716542d951d189b613d28e7c77d0ee1472e2738536a38f03ec0ae51c58c3a1aaa8ddc39507e546d624e903aa2571cdc3c443cf81e2076a1e2c3c500320f3a877c68f0b853e363a287730b621a142794f15898a164277cc2490671256e2ce861292b307241bd49418a82109429a49378a8624b60ac853691b3135c35048afa1de1d6a410c7b10d411c5e3b4876b0e8a1ecc27a86810d411c562d0859f0059148e29f86aa86530ca435585230eba1e2c8e343298e2e0ca44a0854710420ca44a083430e2a236238bc5230eba1e2c19489410c661c5c4ac892d0a8e20841a1833f11b222bc1aa91ce925b148c3ae878b0c661c5c4ac91c50d551d862a287c28e2f01f403d86008c0f0b24895452380f201f438b84d90a46148449b45238c0e0ca44a085230e2e1abc321864d0c9e1acc3b087cd00ea01e403e807700f613b427384ef07f224b44ad8539085e12fc2c68195235e032c78a8f0f039a13ec0998ef892b713bc357864d0c9e1acc299819b10de032c0ae84cb065e16348d78f2690df193c32680cb0372132c2c641c78c9e032a0dcc1c70372032a38bc6070652250429187610d561c5c314893710de14dc19e8345115e0564410491b8f6641ba291c07900fa15342ad8561126e24b4270852291f30abc32d4607865225043b08717126e156c47c85390d661abc157891b03360abc19489410f9a01d403e807700f6194c06586ab0c0e3c9c07391af0b1923e619489410ab623e24a5c2af0d65246e32d890b8906162247cc6b30d5e0abc244865b0c0a1aaa38bc07900fa1c5a3b0c07900fa14fc3b0475f859e0df2221c2490c290ca68da86ab00f201f4194878d0e761d7c2218761926e1c5e8d8891a888701f403b85411236242c8dd8443088a23e44ad4329a39625648da807900fa01ec3008603238618cc2c9868712961abc358854d068e3e3449b851f0ec21c5c19488af06aa23641a0834310de208410682e90a9247442e1895b022617b48c64f8d80f201f403d85430a4a14a429388210d263e3419f832b115d472e8da86ab00f201f403b91cb1042150c2a491d1123624dc485895b23621d7439c8443088a23e624d83ad11f1472e8e5834311b123e647c85ed1295472e8e588af06aa1ac4321895b23a2473c41051d180f201f42a18549123624dc48591b123761ce43ae51cf868a21bc12491cd85d20cca8e5d1b500f201f403b833d067e21bc41085430a92246c49b890b23621d7439c91bb0886256c2498643237b0b3c33e51b580fa01dc8de895b236a189c312878d1216252c39d8445075a246a8e4c1e704a946f68de91c6a37701f403b91baa38f01f403d91c7129618b430f886f12b2180431986b1067a0d04457835511b1471e8e18959238b188c437833d068222bc46c82e906aa1ac43038332a38701f403d91b2a37b197403e80770f1a1cec8de862f0c4221bc19e8341115e236417483550d661ac419982a9091e196a8e0c6a1237f1ecc3c451bd921646ee24f8442a37344a43ad888d8f661a8238ac07900fa01ec35786b10a9a156c2b0834706b60d5449b892d111a22bc27082e106521c5429151b78902132c06551b580fa01ec312861d129625648d9c5970c0546c626e8520a35f01fc07180caa35b152486580cb00fe05fa8d5c5410a7546a62e687830f41010e02180a2a34f10c421a838f03b9469636c8722a2170f64885804ca26b065c078913481a7168c309408f81a610f401a808ea347034c21e803509c53ee61ff900c9e333c6421f8fb8a34300e40514673854619cc241865aa33f139c29a519d833204040ae519b8c5e118a8ccc52f20e1465e273853f0ab214d28cac0d5006a10fc04751578c3e455a0b0c15d02c2042429a514585b2032426850538b564512822d04508da11dc8205045a0a611ac82251938bba1a4a8c8c5ad0d25463e2b0858887330e641cb8692a31b0e4c1e3518b8eea1d6c28d51898c9a1aba8c3c2e705f5461602b819f0195460e2c281daa3031584359517f834204c28bec6210c3145ee3109086a2f3194c35751778c3a45d63218616a2e70a8c33882d88cf319e4355517183460db28b7c6270d5545b63148288a2d70d4c06551698542068c89b51678c4e421a8b2c11501fa0bea8b1c5a30c3145861c183d6a2bf1914065515d81f204e28a4c19f00ae45228adc393079545661878692a2af167430c51558eae1d9c2bd515388fe0fc2360c6ed0d81454623f84cea29f19d4355428185021aaa8a6d0ad04211cf636e873ca2730ba419c50b986da0abc357509587060f62834c19f20cf03e409847c38c421aaa3e0c62b210d1efe2df83ca8eab1d543d347bd8eae146a3dac38d07951eb607881d487270e4c1c886928f570db415787a98ac21aba0a3c0e9028e00ec88a47a581e2133a361c3a709e5138e03b86c2811b034404643b389c60eca35dc4710d75001602980048f3b044484a408b80ee022a3cac5492171019e02a9138809b01340334063809a018a032c04d00c9053e03c814e811f01dc04743d980a60f6220cc07d08310f5e02983d687b7014c1ed421f80a2087a093c04f024d048e0278122824b013c0924121809e048220bc07d082d024603b80908f27127c2204781a0d2)) (q (ReplayFast.packedGroup 6 0xd8c1b38ce31132225c9458c8719724a5c32b8651192e032c1a0834317922a048f981b9199e163435584c10c5a32a421883c5074e1b92928c54720da0d8c5408343190d372e7c4835518e535f649891810d320c7419f8d7d0a8e2a041ad906c9afb0cfc19d9289067a0c7449885610f52460434a86991afa372c84e8bf69b970abc7c4835f19c6225c32b92949afb0cec49891810d3235f4654835b1b1d35f634c893123020cec928833f25121ea415785610d2a1a0433f8dcb0f121d1c2c58195252e1b0c6be52978b121a0c83a528991c649544124d7d992e0d6c6be525199720d6c6cf4dcb8f5218cc2b092891b963e24928928aa52b15141b680cb25270744260858ca52303c42c5528f82fe4a3607d8164a517338c3288ce6a14f1a4c74fc4890c160e7421749318d2e1a6466389311d0e156c3598f8906c63a7c6d649318d2a1a5c34c8cc7251636b449883631d3f0cec6a14e2783723f5a498c6970d021a6434a928b1b5a3a6c66386b30d6215942b186330cb2194419d8d4305de3a7c28a8931125e0ccc19a823b0296429c71390772102469e3c5875ca14f032c26091a704aa026431790a6a34f088418950a7a34e429a945ccc71d360d6c7c485650d6219642b18931125e032c0e8837a9b974a248c087a9055e18cc4708dcb11c6321c32b865106d60d8c0658dcf19fe17f42ff8415082608f46c78bf70a8a130404c862f08c14a263d4863323024a2c1ad8dcb1b6e19448cb92891b9d4a2e3d4863319c6333c328919719ce4a2620985fca2c71ec43b985b0a1bb0b840a690dc9fef165c2cc8e3e9fdb19243574fe9807601c27f1c3ab1fb7165c2d84fd78a8e16327c4c35b0d653d5e1d485b09e4706548f24f1f87563e32459c6a902fe00fc05248b18e761de2450c6350b3217f243cc62f013e0a1a428c3b9078200b2426c0850106458a418c07524b648fc2f847c98e6e1e62067c07510f222ec91f88ad114a021403f80250026020c04080cf03f20a2417d86a90c5e188c348853b11420f3445988a9075a1b9620a901e819f1a6406785930d45033e04280830d3247dc35183ad0b2e2284459862f0c3101d64268075116e214405d80af00fe020c41882d905723cac1348ff680eb2134428887902d202ec057807f0026008c11288311e46085c10c88b100ce179c456821103fe3b7478f80cf1eae02047c480851fae22c432e87c900ea061c32486e51fb53c8e428808500fe004c04180231fc63c8c7f5826304ce3f947e486770cf608442df845f1fda3fa421c88a0a50f1d0c3a784fea493073c1bd484d909a4922942c0850102150c29c4f05a50a3c2c21c8f04a50b10ec21e8f6ca50719bc26a528185b20dfa93fc1cf06fd49f62a6927b8c661ad28bac61d22e949e61d685b0a4ef0eb493ac7a70e9613ca939c74b0f4d49c631286aaa4df1054831526d8a921182935c3ad09e549a63d8906e909b0cf442652658f621a9a931c5a30ca2186a434c63310c70d1c358484d909a218c932869921fe1374931854310d1499e3a284f4a4cb0cfc3ff5263810a020426c84dd0a7621a2930c54d0e2e15f292fc6330d6148fe03f80830c5a48fa92ec33f1049496e03f8083059e491a92bc6a9050d495603f808124a91d9629f92568dcb11d431ec63d0eca1b9292cc1ff2475495e04280810ab614e292ac547039205fa929c54d0d65494620a85fca49f105428d524d8a9e3dfa873c69f21cd436634f811f09fe436427a524b89ba13d2924c33d10ed489e354817e9053138483b48058ba21a4a0b4c80502d2489c19f8828a48f18a414352258eee16c2403c1ff23a505a6402922702d2489419f8806a4870a1c05d9242a48b01fc1439243815e0b6a91fc20d0511201e1a386a900fe020c40186990692201c3588633067a1ffc143923f05622094920d1ef0d4148969138805022e489491a8802a47f1aa403f8083059e0a1a90fc0850102487a8bac085010645d291ed11106f548ee2cb85b2a4731ecc3535237868e1aca91ac2e124671a6418386a10d9a1eea0b4c0b9004204e49159227100a44440b49233067e200a919c33f102a48c626e881b89ea1d2c3dc906e82d305a440d522f8ac2162a916c4d508c148ae042808109ce14ea914c6cb09e920169128805244f008405c810f026148968888168a44702ec05782d882d301fc0408f951e6a05a47db52218c8619f290fc4e70ad214f290ec2a503da089a90dc0ef03ca448c14f821105aa0b64312837505ce1aac18a81792145486614f921096cb2dfc5b483a916c907ce0f981f50d25485e34981f506714856831854f0eb21da42be521380f60a3c372521183ca089a907c391079a17a41e3520d81e6134a905d03d0af23ef2904c19b065e0572903c1950195481607781970195480e81184032059480624683f6a3ff0a7413991fd83ce094a8fdc029022947e62cb86a2a3ef16dc8fad07f0d411a0e02b8682a3e7139c49651f18b2e16d2483d1e50196020419c48e9a3e223a41d58906a3e30eb41d388f6a3df198c8f6c6c90f6d47ae3a38788a3d3186c310842c8d07016c288430b891a1aba181c3030d060c2a8f3c5fb0831053e0c380f7029d479604182a70195478e15582248da31af436840ad809e02b28f0c0490059477e2d28692a3bb0b343178099050d476e06480b7044e005c03751d98332) (ReplayFast.packedGroup 6 0x96c0158434a3831a548e088a0a5df1a3428552ed862a4bae0cc810102bd4ba61d085c2a5cf03c426a52e586aa1aca971c60324721e228f5d1eb09e94b8645a8434a5bf0e8427952dd8f0e1e5c33052db81e60b6a96cc2bf14994b5e8548692a5ab00b417b92d389d61a4a86fc4dd2362437c279473d81be1cf2901d2031dd51d9e3ab8766a5a3122433e52cf87ce4a1a966c6a509ed4b2e8ae8148a59315fc26bc4d70d4d4b1e35291d0a58b1dd43c48602a587079c2e152738b2a49ca960d12b0b654afe14e82daa57b06ac4f0480980c62022947c06311d9223634b888ca3e707b4152825aa2c7151c94746bb81b21aea86cc69722c524be311892e8117136c86c402f805e022a8ccc5432579105e2348416892f152424b41438326050a4adc54323e5225e30f895a807300e444b50cd833a4662306c60d2199420e1529082925b10c4217802b073624b412c52bd82b214e295dc6a92573056429b869106714ade24f857aa56b07247eb52b383ca0892958c2ef06254abe1aa86b0a55b0d6c35852ab853e08aa952c1e5045147a68f48614a547199c8f686a68007035c00152a18d220c5a002c2e90669000e0018004a50f139c2b4850aa50715a48e551d5a3aa0cec19f8aa0a4270cec19f8aa2a3430eb48f8516389b614028a1c0f301de163a887c0eb05b5442e19c8273217d429e1d683ab16c53f3673c83ad1c953ee62db87c90cc5038607091a09e6f079c1084ef58d260e4c774c5a70059105e1c28439082d338e2eb8ce28d7307b435c4109821214cc0b24ed78c4216a421186129dab151c76d492f84920a1248bc29f044d219603c80f7030e1b7a3dfc6950b2a458c350470b8c5641ea36ec4dd09e51b4611f870b24251b3e22a914e8d9713c434946758ac214422c2c0571ec91606355867705b1138e3db86a088a719442f2444b87f619d21e4c7b70d4d087636586a680c7112c03183fb00b601547759027122e0ffc8114063843a112a000c0d704620a4436e80ad0d9e0004031421d88a6016c1e4821d0a9a1a0c02c8057204e3d947f7900b09f608c441f4453879208742a6868307f6030c06080b100b6015c02a8011003a3ba47788ed709f6453c26886ab0c5e188422b886504aa3b548a1892e8793087402a8eeb08960fec06180b100b619ec26a90270896153434183fb00ae01541ff8f65204613ec1e4858702921efc3f5444b80b63bd48138401205908761fd821d1dea442c20083ff08a6112c81683fb08020ffc22980c3018202c433d90a709a1114e7e6903d0b0240ea225cef52216087422983ff07f6030c06080b100b2015c025801d0d560f2481e8f6f1fe23ee42c2914f0896035c1488fbd09a240e40c184370c5e188422b847104aa3cdc2718ffc88a70ffc20083fb20761b4435543c9818602c422983c909a1429e84e82d889c700bc2714fcd803e00442a283c69db718a4355492f84c609b476d48cb925e232c15d88649def19443584917803e004422883c689c7098c27148ff82b2429a33ac8e911fe0ea448b444b818602c433a844b09a11b4600f8011079618ac1e3421da21608741fd80c30162016402a89110da23b8c7e68eef07fa0eac779893b1dee13527e6c21d128e24441d086a70f621d1427b4ef7a506179c952893e8da3087488583fb08023f3406180b100b21b4488784d51fea3bdc7f0510f80b2443a7e6c3ff08020fec06180b100b240ec7f884d50cf63f347dc510f8f8e2112885c05b204d3f3611888449def08bc42246e18d421b143d740078e4e1c9437686e1000e048a10ec577043a3bd602a8eea9ddb1a3428749238bee17d42cd85c2811b0a4c03c808c8f9b16542d847c78f8e08bc1198ff50cf63f9a3e3cfcd1fc208c433d8fd4843b08741fd80c30162016c813902d07fe133c95192a120451efe7b2813d1f6d1b4600f80110f7d087602d821d204d18f62cb91630d4d12962128612892f18bc04f8464843b128c1fe821d12c61a9c3d8874509ee248a1e4c01f0022189c31283c8843b0ff42008055043a3bba14cc389082d087600f801107f60f2c2df85e70802125c25284a300aa3bd476f805500b23b8c02b8ed7043a1ab495287cd12ba18f43538183221d087602c80551dc6077c02b8ed700963bb4358818d06020a643388ee9045a1f1c10e463d80b20154771804b1dee4a9414d863c80cb1b44032400d8d3e136c94384f280070034001910aa5530b3c1bf41198236046436f52a78c5a1aaa77ac05b00aa3bd4200904ca54b016c02a8ef70b923bc23fac887127e086442247d18fa21fd43ea52a3818602c426a8627099d1fd610c87f4a5431144355529f86aa0df294ec5430d554a6e02c805706c60bbc18d529980b201547708fe504663f227e9c231045e3f4a94ac62d041a43be87782faa517016402b82e7062d4a2634d875521ed4a0e06180b12505087e02c805706b60c62002c005043d4946346869103ed429e17783349b97077c14d821e9afb42bc1f94ce3891a0fca64bc5a30c3524c62ed9210916f440c1124127830e03dc09348b589d222661ce86928287050c099489781c201ba372c6950d3224c48c087a90ac20abc6be8dcb24a21b946b28c730cae0dac45b88b5019633fc1a0906d17c206e404a858d05ce4a3c26084e7214e465a372c9310d321a548c087a91afa15846e59251055e))) (q (q (ReplayFast.packedGroup 6 0x52c8e6937504aa07d40b6837d05b202dc358865b25ca1a4c2a684d90bd22e5460b851c972b30e47158ea7172a37f4640c49d277521c610e8a1f043a48549f1478da462320233fc4e92115087633282e90f1a435c1aa814b239a08ec9ba825503ea05b41be82b10d6218cc97286930a9a136410e88710a3a1d7433f86c90cc639ea438ce5f183a2dec9de8e128cff1d6c3ae87b30f161a8433f85fe843b0874996478d8cca21c43c6923917ea305424f939b164548e61a08d8d277a2d7a438c66510e248e49e4849f274a2fb49cd8b1ea74b0d049de8b58a47321c433292152472302c1a08d80a473127c91c8be916364e6e15f92a2a4730d049de8b54a42b4f043324c17a4721d6a438d3c720d621c49e78c1690e310549db810f134e0ba49c7811310e24e6c5fb81b1242a4e9461a53b7a76e0d0408789e4a76f0ba4089938f02760d04470939b276e4d6c9c186930a0a4c7a9dbc2e9276e4e9684686928ccb19949f290d706aa052c8e68ec31d5238f49d2823b0eba1e2c92f9080a7cb19949e853e398720d046d853d198960d046df4a1f983e0d046cb46658cca044c9f1810f21ae0d548e68e351d6e127c50f816d06fa0a7416c80b727a21ac2809d37504a9287e50f8b9b099a01c48098e00a7c719949f0cc43068236e23b3cc1d06823652332c76727ba0d545d78ed318b6393415c849f0d624b94319854d0cca4f7e3cf857aa7bb316c9ecc3411ba14db66128fb1868236723c6cc590682373a3b3c1130f1a043c86b83550296473411d8fb10ece4db435892e50552123c9e8c5e90cb54db65018b77099a01c46f184a3202701847794767a1ae052c20a849f27161d9a7d8ce4f082a3ec473f91a727453ec692f86008f1b4f449b693d917d2302c3c6810f082a267416b8b1b03620afc7d8901301e2076c9edc0c709a54f669b693d5868236829b6d36d27aa4f5e08789a8a7ab4db41a0810f13cd4db69e882e902264e3c9b68bf9183221d40d8849f273615fc3b4874526594db69b693d386822d829b6c2e902264e3c15c834105ae36444728415093e4e6c9b68daf0d2613a42199014a027105424f9012a7a331741a08dd2a76f4edc9e7c3411b1d4ede26e84150682321c6d6854f276d4f3627483df073d4f2e8f68666a65b4cb434953c9981e0d046c253c798820d046db5155a2aa146a9e2c48708614f0e26c8692a783137498653bf89d21a4a9dec49f27770ae495153b99b460d0461553b78ea2418a3cfc76d0f3d37c624f849b1be148de2a69236a19313842a790c8a663153499853b58576198a86bc35521ad4ece243842ea5870ce419a82a725851c261d390c28d7f08ec2ff423f825a4d6a0f0c1e10d7e1c2411f53b18a9a1aba9d7c7390e914eb634c86a4a75715347f646a58d4a1b729d4c3a70db94e9e26e851ca74b38f49c98ea920ee3b0a9d1c4dd20ed4b0e96182552743005c01583c6a73f0d8c177931f0d62193430685750a0a1a4a9cec59b0d254e6e2d0859f26fd4e662b4895a996b1a6434a8cb4a72f08742795395a22214329c9cea909ba39aa916c07f010a02bc05e922c8fbb018c3ee536f804e13c49b75391803a07dc12580caa71f020401193588f1b10c4243878ca71b166431a85fe8ecf15ec3b3851ea71715349725389893e40b29c3c08101060cda9bfd37f005a4e160aa9358a7074d940aa936526b605440995381816e15d29bfc2f505ee00b29bec6990d2e31f29bdc1db02fd435e19b808321ad4de606480b705b14c4685b84312622144a9bbc35506f5435e1aa90d7066e4dd615486b0997f1a5c34c8cbea6b70bbc1b1935b06354dce0648574a6e30ccc3068692a6df0bd42d08692a6db153c8aa9062a23b013c88e536b82da42fa9b4c1c506f94d9e0a59076891b12341f8536585de0d8c19a536385de0d8c1994ef5805a0bd477a47518eb61d4486453618ea21d6a9afc1310a254d762d38692828301840a0535b8d720cca9abc68d26ad4aee17792bb01f60ce29acc339066a0a9c12a535784421792961d2c304a94d562708c1aa37b18a48de53538c660ac433e5351a3ea3f6a9a7c1f90d454bde97b8fdaa69b0eac97b8fe2a69713749a4c4db1d114d1e1d690dea68b137461e5343844a1792995d32b08614b0e2d092c2a68308ec19c5325875a3e3298dc1ff0d454aee17783392636057a496c6a9257624b43c6c4890d5d1cee11d91b2888b4c943bc4271875a1e243c687370e7646841388444a67f0d9c359533d8efa1eba99dc5950d2a1a8a99cc7b121f14cde2998692a66b0d44483533387ce142a458c445116216d2998c6af0c6617f2997c8b11fb5010602080a6a573150c95c489987362262995c0c9016e4caa996c4d909e94cae16a92d0a653170c2f683c6a64f010405153258e9613da968c47d25a14c8e277815b0a6d4c861d687bea63f0d8c3594485872a1214217531d89ba136c740531b85de0d84199531989ba4bea98bc06311e94c560d681a914414af695e8aa691b323642be53138f121cdc7ed48fb80c623ea45ec06311794c460638130a61f0a7412d530da4521a9a985c78b23654c261de8496a60f12f4065530589d200b2981c493092d06d60da80caa6030e7421a52ff8c0e19f297ec4930cc14bee2cc86950dc14be62cd85e4a5ef13cc97ac74b0ef14bc624482a925e14bce0a691b0a5e3) (ReplayFast.packedGroup 6 0x4e643c68c491872137448a8bc106c64d949b1814b0476231a48ac1fd01361e3417b9399187248c4461478d918607f417b809b0f1a0d048e6823b000a052c9cc8dbd1b621374463d06b24c91e361b1834127321e346d848c385ee026c7338911122a307c46190d706aa4b9435881510ae218cca0c82611cd1080e1aa86b121ae05449728571283218cc9cc821d05d22e548e69307049608ec1018171074217dc256845c9187026c50f41fd85ee4e6404d8ec31d5236949e8409b85ee07f404d885f86aa47345ca826583ce42c211fc757274d026e04d826527324f045f68c3f10be08fc9ad899f022e06c4352c6a70f721bcc09f42658682026c13288c3000a05448e69399118e1a946e7939f26b5231e46191cd04764e649e08db722ce1ac46c28633075a080a461c34127824e646da925f04c1099613283632732217c9e08c3e90bf4f0442f43c98eee0f2242fcbbf0ef71a643b3d1f90ea307e485846a59b6a373c64291670d3236341d686a48e0f31fc6db869922ce1a846c293250f611ae61748339047647aa132c363273209941a09399278236d2132d3c1068231fc34c8b5923f1026e17493990136316c621826518ba459c138c73b1831099604d93d701362fe40d88265164d09a62b886ae84cb197417482bf05ae0bec9b58fac81374f641a093991b72099413084dd269a35fc47282e9270a4e3c31986351b9a0f9c5b081ff057248ec3b8877b0ee61d5c3838797046a199c1098493093e17946c8868d0b4e16942a49217005a052c04d83bf281646c2132c5971b72374c8b38d91082a0eb4138860304ca09a2130c2610f2e1dcc3c3923b04ca17fa0fec2f727320874174938f03fa435c1aa92e502a21ac48e68571172a18cc98382a90c1a08ec35c801d03ce4e44a0c81c502e605c41be86ab056244dc318845d0742080c6128e7b27fa2e0a101d3130bfd07f675382f7273207f41b1823f26ca4d8c0a5823b26da1d9c3a88341133a06c410186a68ea32fa45aa871383fe145e3a886a683fb4e6442f8005239a052c11d81fd184a30745f48bbb021e26740d8906f04071ec43dc878720d61db48d985170af907f691c8fb127320d0434c91cd047600140a588c71186365483787b10f0e41ac8d984150a2e36048b38d9f27ca1c4c10181fd07664d42835c7590f0e147493e85fe90bf4e6418e83470ece41fc612885f17d22eec2cb8699021e26740d8906f283e1ebc3dc87bb0e1e1db438d857f0afa0dcc2a880df20d61a2418383050236145c30181e30da141ae34c8be90b2e217c18e81b120de507c3d887b90f761e8c3b6871b05c615fc2be83730aa6154406f86d1236617fc20a865f1816459c83546d1851e1b4283fd07f24730d0463d507f86821a649f2834103fe2d52753c2f72732398473e941d1b4b0ba486b835525ca052c35891cd0a9a18cc9b8823b09b217fc8d3851c9b0f4dc435842f785ee435c0aa815906aa47349dd8b94982319342ba4751a0fe48ea17bd2390ea20ba475382f722ce361c1748341182231226c3cd871b790bde08792390ea23a9c17b8da5270632fc89094169b4b369490ac697258d0bde3a8810f270628a417b8cd705ae504a753c7511cd6394434b8e670b2e307c98d8b7c8ea3043c90a9239270650440a5875127d25094a108ea706822ef2a10c341177d1d460a594232842509c3a8834113511d4626e8751068230daa13c3411885509663f8ea718f9508e644834117954fa634c93e8a84336e44f38daf0a9e22c626e869f11614fa635087b10e8a474427a84dd277148560879214a7cb47e46ce5215a70648e490a814b27ca5074a10906f0f721db41a093e91839508663d83411775504e6258e8f1b7e3b1408f9412a83f1e243d9906f283b4f54614541ba78e47c2458c11f1161506632790d326d2032a9b0d2f5234122c69b0851c8f7b1ef43b8426984d222c2a0bc34118714e160139384982330e4608873b183d50569ff85749b0f36c439d8d86a8270aec7b1541185d24f22a07c48b0d5d1c36042870ca81b047c00647c983fe48ec3e4826085ef476409a802705ee4d62a05c41308b950262ca87a2a80f011489f52c1857e198a135c1f905f509862cb866304c209ac96085fea3d747ac2ffc5970bfd485e90b9358a80b140c2f253e5a7ca3652a01c5990d3a18d4a00c2190b994ffe358848f0d6510762b6841d0a714ff60ff8fb8a6c34d8427f43e38ae20f8c28848cd890e15d2433c8cd0682219a983c489113210d2256c4ad260d4fee8d385fca7f300ac27853f787c6196a9fac3650d620aa48e653f3868230fa9e7c3ad279d437e0ff93b68e7710541d686dd21be1d240a5878b0e760ce29f8cc21068236629f7c34118094fb62ca8c52a7d732cc503811f1ca54fa64ce8c1b03624f9e2a7857ca7cb31ec4ed8d9327c713843a853cf89ee1d243bb8fda96b32fb40ff8b58a7934d6419c802727751d462a7875122514f1e3ab877087f30e641fc53bb805613c40f953b7875a1b749d8d2f50b6d4e961d692f6a6df0d04612532d80564dba96fc1a50af94b0e2a684fe843b087491cc159242b0ba48dcd0bf2161404e34b8bbc843b1f0410e4ea78d2e46e260bc4dd25be170a438c0c7099d087610e927105d205cc4384b9586aa404c8e648718c4a17b496146658c664ec210ec2e90cca087443890d706aa)) (q (ReplayFast.packedGroup 6 0x49b6178926c9dcf139c83f423384663b9a936c2f3005948e624084cea3ef0ab4113400180a200020c4d02d20563fbc80e90271dd640cc7ca829b0b92062435d4233846608b477051a1841a0a2a8cdc09f24d93b9e7f28fd31dcd45fe02383c705ce0e4a8b5c4db1a7103f607e80ff0d25070605b80c703b506d60e081b4a1c715248cd507f8a8614d283bc1030a1d3ba624d8ee89faf06e4065809522c53eb627785369eaf0a8c16d4ee9874e40ea6dbc20d0b8536c604a828686a30d448b54da38022007c02a805b079a10426c3c937233232d6276842e977b143c8bf850a925b165c7ab48c580c6216a39dc23b0e7521860ac853a9053506c83b473b8826180a383cce91d42047c51a44b7896e132c48346e58b2e17f22d3c3550665054617481508597137426d8e8682a3054416585a68cf3136c5c442cb813649540e4854726260d54199837d059619e412a92b5003a438a2d3c92d02a2026c2a386ab0c624e1404d9255265e3eb2130c11f1ec90546174815082df0d84483415182de09840a8445786c64412130c92d118a459c22b85a704c24fcc1a08c150dca2f1a130d16704c2137439d834110362ee2130d1670682303c5df83ad04c1169e04d88c5125a4e3c9b791670b4e0d042cb8c0b1776105483787b10ee61d643c38f5723662ff411d9297067222c49b345a7983a32bc34c885f16f5115e04d9167118a24b49c784570b4e36d46c68c850dcb0eb49d645a7a2ce231449685a70e762f9c8b388c50e7631e434c885f16a5169e32e870688af459c6ca8d9d1b0231ec34c8821082a165c3b987590f0e3d5c8d98d7104764a5c19c8d93029620a2130c69926a105be0a8809b0a8e24b49c5826102de115c4628341187e48c45e3445784c223140b78db524623212130c8c502de4e3c04d826108ae2efc26e934d21fe2edc34b92971779115e34c90ff26a2137426d83ab27724a5c6004261918a05bc04d82610682026c372816f224236da130c2610c661ea41a082f726fa43fa17bc4dd09b6368a0b7d36d118a169c462931301364e3c60e886117761a6483782f726a21ec43d787b907421e1c3a786f308ae15843d491a10c664c1c2ff816f2681115e5dd88612626151c4588c1b023e13fc09f854d034a4c4422b817e918b026c1b191811b61169e04d88c504c218cc3d485a6918b0d046cf45a781364e3c9c293c91dd2361c1b286932626098431986af0ac64c04462907f02de169c1d08cb526a10546174815092bf0eb491c46b98ac23fb222bc5470d56115c7eb4441838648ba138c55b126d054604d85470d7209c462d895f27b24e2c9bf84cb096e07242a386ab0cf222cc3948151266909c613886b9013611048fb932f86aa460294bc5470ac24c4c8d09296a3ef026c4ad93e10e7647dc60c444184e21ae404d895b0a8e39f470e8e61082a4e0c24993911be60ea49978440a72313149c5c6310d554e0e2a3918e92b715644ad46b98d7209c29bfc09b10eb07242a385908d73026c8c0835527ba026c8c08355283a4e6404d856123024c4c9c791a106aa1ea431993e109ba1ae40b68fd710ea3a4a9b5c09b26b7151c35553558dae474a989c36702a20cd2988d1a11d2605b47eb52398756378a8d3c3ad234d485e1b288678c9e1ac2138c09b271e151c43382710392435c1aa837d02a20ccc14e8255003a1aac318866d21a647ae2b186b484e3219c8f59217185209c462d5217a7b247ac43393d50e7647de1a08d90918b0d0446251eb925a4f828d8c4db2749469e1d58dd890df151c43786aea3430d9419982a90d6922c626e935490cf22c443345a78136054474985a726fe46842b19301008e05ba8d0c6af1fae195c0dc48b1925a026c9c2938f11623eb67d690d6a0d713742708e58916322c443ac8e5068221d2458c09b271e4e1449693c91dd2361c1b28db102261a4c0a8814b22ce3a4c83f937f02da043c7eb854d0ac64c040b788b1074241ac6148bcb186e50344d448b19cfe33ac51b88b11d4541fe1c9839d02dd41ae34985a7068237447d88dcc90cf24b404d9385271e4f244338fad9dd20d546c34867925a219c7d64fb18c6a09827d6c92d279205449c7809b27ea3a4c2a3816d0b213ba60a884f1003e0e4c1cd816f1d4f0d949ba833282df151c749845d02de025c7eb856301953a4e26084af019524b604d938f0a8e05642ad833526b24cfc8cc86ab06ca007449690cf083a032a6ded1a720ed36c608793829b4b4f149884c7fa1a60dfa624c693172b16947744a1fa6ba00b24cfc1590669245634c885e918f153435a48c38056084242fc59726350f261e485b285ef043c4ce421d8a9a104c28d41fd875a11148d0417189d2477a04dc85f02e2026c10e93f103fa087417b936502b24f0461d42f7978641bc3d8874505ee1e369258c3a85ef4e648e88c2e83fb05c410e809b03fa4fc2125d1d11d2507f61a081fc8407492c66541fd843a07f49b28159278236ca0fecc830d3207f48908db283fb4e649638da682e3026c10e8e73043a05c486b814b02b23ac492587430eae4e2c9d34171843a31441a08dc681370bdc04d81fd0f1a4b942b890d702a202041aa86b1273208741748b95239a4c1c9b8801d04961414a0c935b02e605c40b686ab06fa18c489b820308ba31245cf8cd5074207fc34c91f68f1b230c0fe809b05ee) (ReplayFast.packedGroup 6 0x1a1c96088d08d0f251449f86950ea61a843d7870f0f6e1b243c18633043e221c3fa85cd0d0e0c141a383790562198a3a9c9470ea6218449f86950d421ebc38792ad110e1fd4431830505c24abc45544438c46110a430c06311ea016402d85e912761d4c2f292ad0b261a3c443869904d61a8a3a9c05900b6223c97c893b128a251c4308753110d223e4a288d1127e02c406082db057e01647f382bf00b640442e4901a90c325142d78861128617c402d80590b461792430c69911a2018c47a939b0926016c02a9351074210423a9c75325364ab43c7c8ab067623423a9c6330e331c6410f88d08e331a9c15f91ee88e7153423946e38c3a4e7a361c09f21c518fe2a18860883b150420e458d8c1e4bc2260c53f274d055e2a18156828703e40a14119809e046222fc04f0dc5001e027800688bb117c354845c858f0b3416380ca895f14fc2c6411d895e04720dcc0472182045208ec11d0372225444885910b1e14fc2a3854d0ac215942b18ccd196e29fc66280cb09c213d43a187570a3a052c0a68c7128220d541be82cd21ad12be08e81b9018a13042ad84af0d5a16442a38337284a31c2257c11d03721ac41b28c71284a164208ec4af190a4fd408e44c192961aba08ec11d194e224444a8e930aca12bc64287530d6512be485811d194e12e464a863f198a1304257813b112a22449fe86b10d661594065865919c20fdc59b807307a60184778463f823a329c2a281b9245d04762498895283e04743d48719192a18fc6738ce90f5218cc33087970f321d143d986a10d021b0c65b475386ce504a08ec11d0c7f1314337863e823b0474662849319ce18cc674866123da41ca38cc4c7098a46042b0941c8c7f04743d48cc5037233a434b863f0aca162c29f8ccd224232da31fcc950372242ca0f87a9198a33a434b8493027604dc31f86b5220a15342ad8ce107ee33341e984e11f823dd427e813d0ea61cbc202463f8996507c0dc889511224ff464293a920e5171e38c863e823b339c3d48cc5283e10dc249890b1126223c67486970d421ec43db87af0eb21b243a786610cce0a4c35886af0a9a156c2b28ccd09c213f427f851d0a3611c41c4811d0b8e18fc3c787190e4a1b9c1ec80cd07f613422e3c74f09fa225444890f70b8e3254362907506460d9463854298cb21ac29e5d3cb0d41507615791490cb60f9c28853a98f621d149d4941d0b154ea629f8ccd275232daa0ec895112215948db921728270cec638513783f208ec141490b921626ec0dc88951122504ca139137192a12cca0e837aa84f46043d4835f06ba120c06580f306fd19ce33986b4a26f26ec1fd81b928264ddc638890b112a224489b9427283a0ddc33d85f4a84f06e42b1858b284b151ca11c33f14fd44de89b941d283f158c9f851378d621acc1bb86590aca44daa0ec35f27fa03b49655413921606e464294131f6e19ec1b8900aa82733a464281b928261e643d986a10d2e331491785472841504e642890b0926339ca0e8666921706e42c889bb2826242c3d481b9112a22441bd835f06fe163c965856301d6502aa0bc047078d242e674890b230233140dc85910a7e333465b84e1281b499c34b8820921706e4356858e8dff0654157858901e21bfa0dcc1b9281a29fa0dcd41f0d661abc1579417112a224448581b8a83b0afc59b540da83e1acc0ca86af055e5034a0b8895112250744dd81cd1216032aa0ec167027650740e9540da83e5034359541f912a22442b1941f190a0744a0543378d620aa47538337020e057aa10c34314fd507e2b1889511220d0c53f81b927eb0cec9fa8c70a83b03c42c4541b86822f1aa0cc1d127f9071e32681c6a82f160c359940d2827151c53f941186863212a06c1c914fe0d5419f8c70a8174ff435886b306f648161bc82a3854648129fec35f06ba032a9f9c1d106f916362ad858ca7e3120c35753e985160a24163825aa7cb185484185e4a7ab4f5416c4fd5810201fc7ea53e180fe021423153dd8102021429d526da06213ec81346f9a4da4b4a093c14f09f61be43758126a7b311f426753298cf6480a2d0c5a126514f5e144828b0592096a9d9c1e521f54dee0bf810d26f5477e17391dea74f15648e5539f8c8218529bdc08100594ca6312939e9ff33fec80582631e693ca631285c3008e3ca27eac0af01724dea7e8c08527653cb60d183349e5318949d393289e433c847fc8f2d04ce3f52790cf2104be09b47944f219e42098c7e847c78f8e101a7d6c0af01760b520abc1571f594f5614e82a30c294f4614e825290e302cc4384199833204ca889c0c522254f260f38258a78b06640808130a777133c33e53b9833605929d9c38f00594eb61c792d108594e9e1c785c2a73f005c01593289ccb2df410c8e64a08b0b3c145447388e641129c8c2a704b54e3e1cd842c820b015c0cf8105260a04e29c5c3170626067c0995385a68219fe969867ea707126c1d38446a6ff3bac80582311fdd4dbe09690fb062a4db61558226a6cf122c1f9534985ce0c4a9a0c2e70d2541fe2a184ef02ae41fc9d9853aa0ff150c83f8537085e055c857506ba0d64d24730533582a614da997d2d108614c660318233106d3f4e086908a9f934a5c3494edd871a4a5a119c2331dba3f4c7e45311862e0414349530785c24c62980c10d00594a5e17582ed0059)))) (q (q (q (ReplayFast.packedGroup 6 0x12c6db89cd067e0cec4b789df27521aac84389b50a8627e434c82e1140a28541d684dd0dae3f6a6dbc4051442283e2cb92650ee61d442d9441f86aa0de2187c30f0c4218bc4d0841f139a026c1a2896e883f0c3c317833d13410c3e20f84051b6e28a42028a2113f228141d6830f141e1a5c435cf8d10410c3e43583e7061e28942d1865122061ac2187c86b080a28844fc8a05075a1aa47ed87710f0a4a8c35786b30a2646d40cf80290b4a4efc1878130a54715342b487bd1429440e1f3863d8d261794881863ca36b17e44fc8405144218cc32b86e5085e105450a85690a6936de51089f9140a0eb451389ef099a0f148da486b89b2101451089f9140a0eb443592f7144921ae32886230d622684435833d139921ae1aa8db68c7b0aac1868224814f00fc053441f883e101451085eb13de0eac502441f883e168c512840514423f6c3bb87b70d4e28a220fca29080a288420f86270c3a27e451285eb0c79107e2028a210c92107c4d085eb13121c4c512931708261e3c0ff8fed0a9a21ac4da81ed0d32179435086a321561ec434285690eb2146c50a486ba20a1e3c15393170bd6107c3248fed06c64f94129886b2155107e7f68405144218a42f58a29083e27e4951936f0c7a2892951c04b0fde18a42f584051442107c8828fed03461924303867d0f4a4a8c512878f04922734954833b13bd4a8e4fc8a290c7b27bc1d4863c883f012c3f78629131228a42f591051fda068c32484051442107c51285972546181c33e84c3019601cc1558369136a1a649a78232a54718a43248fed0902121c8de919b13be0d0c4b7441f8c52194498b878f1fda441420f81a323ca181c8724db78682277a640d1230f36305e17582fa880b179c513859b0bd227bc4c48a2919021a9c3d887b70e8a1d64364840509b2305c6db89f90d56127433086330d5e15342928a150a36104c20a80d31449305e51485e7144e17a435387b70d9227bc60b89f9093a199a60bca291312179c513859b0bd232044f786a70f6e1c143d8874521d228545028c170dba07e411c84032545101651489890bce289c2f48c810d4e1ec43a2840513f21aac5028541249628526dbc2b913421aac2a08a05142a137427983a11b6d10162cd869305be28a44c485e7144e17a435387af0e1e1edc364872f13de1274951939b0cc2277c31992ad0d6226d41a3835d0d3222dc18292f904620f442024c8193de18b431589a1190227e237cc6f900594ea61ad8f89255a0dec1bc82a3891e0a8a9d3c6510d5d4e7e2b986b2a6df123c24380d29e5b067479642e384320b8a7a7cbf31b9208f467d418b830e06040c58f4ea66f1a5c2a790c48f7b13742cb83ad0b6210543de51f5a3ea3f8a86dd0c309b6436a927c4e1249d4c6e99b83388dc7168c37153178c82034a978c421073d4b76154825a920b1a7410c8904a5a311fc1fb52c1a7fa1aca948d2910b114abe775813d1ec94a6e8818226a3df07cc12951ed83e6431a898c6ad0bc90e261c4847107b143de34c8697191d438e0ce815ca1af068409b42a5940638a408f8caa83db07b4152822493bb4acc01e80b522290666075829f05b50406080819892db27740d881ad12d927764ee81ab154515ee23d846f0af51f2e30f87caa147013c0288308882f198420b86e48d8318a4142418d8612063402786c08a6f14fc2ad85369fcf03e409a42ad855a08aa7e0c19f026d3b9e158866699cf073c2b094270b1d33860968148929711a42544947821600b24a2c71b06e5250e17393b326dd24fe173810f230e0d6c022831521460dea49dd3c50a2506361828309031a048a488c6af0ad2242e243842c91eb1a442864645a5a21914309488f8b2e1ddc3c5888f0b6523c696e85fc91a315a477347938f264ebc86140038522000a455c24f0482026a449c19102b9221e06f913090d7140c0f94863a20608a2422c08300fe0a0c41547f581060a94065425788e20e241eb41f584ae094c0fa86128f97167430a478f8c861852396c7450e591d4e7f7830120391c662d184428d0f0b6c119460f80c623c227ec60f085d0c0e0a6912885c70b8418242bd89b613f2159c7a30e220c22032c05b00ae139c2b48512809721144a38719127e1a5444988d10d421edc3d787050e1e012c1588753110e1fd4830890503f242c4455404b80964a6c449878e809721ac4318719127e1a5444988d10d421ebc38788870fea1edc3c1806311ea1a1c2f6893b0b2a173c2e684790f621c143b987cb00b20154025830506060b94171806503f208ca032c5b5046e08d41c1803305660af408c8064920b0b841a4830490d7018c47a86870bda24ec4358719127e1a5435087b10c6618a444a86431285224e34388930c6621ac16786290e3224fc03188f50bda24ec2ca86950c86250c44a877f0b9a087c3fa48958ee61e1c8e9888f911e17fa449c86b0d0e018c47a91bd0976018c47a86870bda24ec4828719127e1efc1d68910911f07e411d828490d71c6449f806311ea1a1c2f6893b0b2a1a5498d886a90c3190c44b4753a5360cec45547198d0e018c2f588f48d0f1d4c3198945128e1a1c38c88868d0f251c430893b0d3225143a986330d421edc364866305621ec43b9868700b2015411981f9247619444a148618d0e17a498b4687928e251449f87530c661a5435087b70d92) (ReplayFast.packedGroup 6 0x168c30d549d81e252728bdd17b295d514623b9450a1c710848715183832e460a443c46f110d191630e8644a0ff009c83f41518b5e054214cc47105314c5e26381cca2c311ac8b052938c5e43a2876c27921d91b0616786c08f1f18743c747f580b21fd2822c629208905de2a29292814705dc051419182da0642988c61d262d19fe173867e866f0d9419b42f385e64c429ebc62927ad21960278864a0ff005483f537586ba4dd299fc56f267d233629888cca1eb011487a4ef38a8a164237ec19d01f605cc37e4ef19de63bc481b54b39dd64b2684f902c8b6316542d8486b875a21aa26bc4d721f90dc61b892c8a9630ac42498666a5eb165493592f524f10d261a494a2a95f422404d53f78432173a352c11f0d494cce35993330a160d749fb54ad838a0dfaa55c69d05c552a632492aca94f15b48c445b18b62430a894d12902d64f9aa52c96f0f6103d6034809501e909b613691bc83ef08840fb54a385c2439a8b4c0f9026525662a3916912b14bb69b282ef06c64bb2a50c3a109ed4fd62a393f49dcf3b9c1bf549f8b2a49a2a4ec483226516c697a85b09de33bc4824549b808a4532a1dc55b0d5d4cd60888946a10715bc3574eff819615b48bc456b8ad64cd230dc65101a6186c311908284db4244355943b0515097e136825f1dfd526628780f917794a6e10c8f59823e0c22770c315062e0aac94d413d9f563d6409e8ee09b7b10546de85fca4370d6c90d4a5794ae1aca9c2c2e72709525e3199426a8a7187ca29549582e200b2a49c2e10f4525062b484e7128152463cc876f24d1523e4a19186a91b434c1be468b8b2a1a6c34551e7a7fa4e7c0e342ad8bb20ab2853c563150b195c3574a5786f60de415186b094ab2a1452b833b14a92a161a0833d15093dae1a2833f17c53b7602d8edc9eb711d48f34f539e0a3daa5b2d0a716ca2dc2136c08704be3d4c1368f5aa9170e641f85489802e009c08a4b67855645c25b2cb65214e0e9c5b35487822604345ca5485808e456a853d0a716c9520e32192aca90342e4359547f815e02e40ec547d847a4e32982c0ff260951ee0e792a8943f0b9c8ef8a1ea8f31c54106944e9f8703ec0af4f1b9f8610f478d419181f606440af40a381c600fc051547784760a1aa3ac4ef09da422a2aec55d2669129631084a4a8e700ac129825905523b5aa38c42522ed22ce31488b2a8df009c00a8210a8db00f4038546b8c4609241445469893e1982219c39d0865519e10c926926a74d4c11a54658c4e41ea8afc6430d61449e35082bf224d44963208718846f1a8489282368c8f191c8af54638d3e4b1aa30c5a30032005c2f2822503da03248f4545f808a461a87dc2e721f5486e173918706f20dec1898045243507360e6858e89730d0c19d8a8e83bb12e40ee48cd833a2332a2ec6910629516e0628226a8b30b3c1bc4ef19de6100c77845ef8b4616742f75457836215f2a2ac0f321354abe9578fb6a89f18b42e1526b89b649aa903c623049218628cdc62f233544ce15792068a33146489951e7870a479aa20c45d0c5e42dc2a084649eaf02d411246fd8a52057a36ac29d289d081690c81df8bce501a026c6711ead00c611781df0062013410286fd0da9476e03791db2881425623583fd2129514e2ce85c288130e34204535789a2151426a45df866a096a1ebc5df0d250bc6178935726b9001e00383d6a2c30ff48b041f383e6096a1edc6ef0da60f6a3c8c7910249514627d83daa89f09cc16c4139833e04e2a26c39907e51cf632f873c895711b4255544b8816176c8ed83f2a893015407580caa3c30e4c8f041a1834204ca026c0d9009910162438404825704ac18a54478bd218b449144098812338a459c6271165511606581c723123d56240867c9de73bcc777840120753bce1fe83ff1de53c0617d8efd808a0452131d43f02c5097e131826704be3c02131cefd04c63d5299ac5432669510e6ca8d81249e364a7e6cfcd1d8d510600c83f28e7f158c8c4404980920f3220cc439129617ec39f87310831252e21c894a815b02b4003800b07ad50fe19c819b066506f60de858ea87b06f42c5543b81ce115491c48af89ba22bc28d4107820e0572543c34306762a1aa1cc34106862962039c0eb00e550de2a381c31e2950d624f857ea2db01fc041916ca8670d6c18a48e7a27222ec19d88e6a7f710549fd851a992f02140418c96a48f01fc0419246a86318ac91683bd27c144e60418081227146ae273853ca1c700a427691ab21c614d2a17c083010a455a497c249125e50b6144942b81ca028aa13c5690d5d509685880452545507e1d68fdaa83b42ec1bf5411a4b601d2a00c3210a394ffe1878a22a7eb07242c547218dae16c238fc7210e3d4ece2b89188a75f07342c853718bca0f9c2fb534f8c46168c30a52a38492094410852698d3a5002902c19725c946d61aa93ff0d6646d43584331866243349b851b5a40a4dda881c095051541de0d185749b6f0ac44474a25a0ee2ef24b7c74523a11fbe29e919d0a2507be1559107044a07bc17d430f861e28a221ac2ab116d10161cd852d08690c3e18787ef0096101451285a30ca21854069896f136a0b9c349839b230e01140f38a1581fa00b24b7c30f080a289432880d308261abc355854d0a4e285493487590a3613745024405880a28842cb830f0fde)) (q (ReplayFast.packedGroup 6 0x184c047412180ba48643cd829f0bd624fc887406ba34a01740a3808d081a00f402a814f0bd6175417c812106c2061c3cd819906b601aa0c3c2f90c660fec0f28187063b441c3584187821e171409d82fd0d263bec20c831d030e0e161c490952071061e0c38f9b1f2e0e142024419810241e47a98fc2880b11bc7c98f8b1f363e5c32f80df0831061e237804f00f2061c07b873d08be0f6e06e8fae86c3079401e85e900ba44fc2ea8633011a045c02a81ed04f6060477d86131e390c7639387250dda1d0488b88871f2504860f2803d029e17a417c805d021e042c89f825d0baa17ac2e28633234a103c034813b028e023408b840d07f6015409080830daa07b413d90ed142a0bf40c08efb0c260e0490491f306c21fd4233826307b21c9c37691171f49098e786903483173e647c88f1323463e82090c5c50c6607949a7812101023d4c131815e824341647d28187009e01e407b818b1ffe40d47df8693080a410423a8f5b0e661cd437586e70242036c17e879b201d062e23c903b20061a4c1c1840507b2414439187311eb5048e1ed8122829f07949b6925e824f03747d9405d93ba00f488a80b5242203b406680b7015e0bf488d914b2176051c0468117081a0fec0f2805d00aa46942f485d50bb23c1c89f82f9062a3d4c31e8a1507360e048fd8167024e0d8c7eb412784ba17642ea85c50aea049c13d8b0b2966402c0a7904d20ba40f432f894a829f063c81984a7204d049e22e82870c2647cc18e832f03161464093807d0dee053c82d84a720911bde81f9037094f0a4c1094127a08641540938fa2829f013c21c814f0712413c14984a6829f1c8c39286f70e82053c4438fa88a3340448069019202a405c7c984390a313c761b191f29297425439187250db21d048ca894b1e753c36027900f1e7241047df829308ea3c2e0c191a29e0f143c77686910db5390e7648e951d5e493c7214e8d882a4d1a5cfcaaf067e3402585c07b00ee01f479340d581aa037478e48af857e0aec51c480f882a22ba37cc38304251b6e9df86f8846f013c25384fb20b23e9c82e82372031129e8248f9d209e404411bc0790e79084e0298479223d02367a881e5011a4db4952818185ce0c52048c4e11b29023604891a5081e10341fd81e500aa17147a88f87028e02340c08f7b1eea3dbc2368efb212a3de439284390e82129c06e8f4c8303411c7bd408d9f0e3d440f2803d0bd202441738147021e088c89f85d90baa01a403391a5081e10340fc821300ba0154046818100fe09f413c93351eee3d4c9a78f09073e4aec26c92ad046e3d8c36d880f15462aac55788c18d2e47e236dc6db25b22c2a11bc6db11823d340d68e8d1d8608dc5cf48c1867e33f2407cda71b8e50346cc46db9eba3d9c2fd8f788303079401e840d0122103c8d280690bd217542ec913f1ea23e1c1118147021e097402a86db04fe09ec317837f1df63c0c0c088c10686203a0c0c2e7062a042c0878f5325764ee47bf81a30196119c7c08f630526060236dc1e501223e1c02a86db1df7021478493348db73e1c7a8803d0bd202441738315044644fc2ec806900ce034c9568363221e023e8f98286811b0b9c18a810f00d20fec2c781a30d264334046835b221d023612e808d010601fc92b8590811b15dc08785c500aa4cd406583811e12119c77980e11e06023c7a58f7d1ec23dcc7b68f431e16014c01a808c811f023c06a80dd1df5023e36d84a70e821c941ec90111ed23c1c0478f7083033d347ba8f631ede3de47a28f0d0302014c8d150478af23d327c3c1e51f0b089488394289ea71a4c277c4ef1ea53dde982913c9ea713b40164f51828a0242188d0330cbe402a048c09113ba0c4401e9115016a484405781e500aa03e4a4a8f509e130e6c8ef42378d2e08da782c5d90d613c0e7828f531eee3c22048c03d222a02d490885d91f0a277401e9115016a48442e280ed019a452c20683fb0bd244fc12e8f870702477c8fd839b02ce3c0c0488f051ea63dde21f8f76812302447bd846b0db71b6c39283d91ee93e1e01e9115016a484405781e50baa28527c2c03d222a02d490880af03ca17841f08a148317045c0c1818b031e3e12235c46b08de11a48234f51828a03e488d813280d703ac03583148dff166431a93fa8b171acc37f858a8087116402145ab8c4616ac12386149e8f3e1c7a881811e8d3e1e0c381831f0d13f624484fca34b102ca2585db0056476c05a8226a2c34584196d1a52329041e0cd832d020d000e200800289ab02cc06384d4a9b70de41bf81cb2265536621c85fca71b1a549a851bfa1f246fc9c654bfa97e42927abcf5700dd285602a803b1429535e273850ca9ab0d145e954d381163a8a39ec46f0e79064e0cf819306f6444aa68c6b105461aca897c2e722b50a6607984d484af0a648978256a4f31a4402d850e888b0eb42229278a99f13846dec14d1b794a26270854f251153361de85f4a9970eac93a54c98a9a135aa63c65101a553162cc9268a9871584359922f032a5202a60ca51057e2c3aa5fd3671dd95176849938f0a1d4a86a2e82ab254152f67c9865f1f5152ee08390d502b952e627385692506467428654b78d66066ca404ab9944e27940d6897492d725ac54e81b115713a7e74f8534a96b190ca1354af8d2207ca185c571061547a632891e88c37) (ReplayFast.packedGroup 6 0x43c026805b00ae0d0c33a881680034a2c90a81810002062c087804d0686205a0c5c05b00ae49842884001830248542bb804d003e02fc058805b00b2015c02a87c503b61f547a48fb51f563b6434c906f060223643dd8477031e1c6c000837283034854026801f034a06b40c080e10faa41bc3d88745003e492c03287ec83031fac087881682db1d4c7b2401f831604ec00f80bf0162016c02b805503b6074c2a3816d030224a40cc893324f2130434182fb1272460c0fc84dd08221aac1d085c109e64ec44aa41998302161408f928b1135060605f80b10276074c0b681db0a8e069402680c103021a640cc86ab0d4208dc3dc87bb05d242c419a83390de61c6c1a3827b239204fc1b9861d023e232a11bc6990d421ee4379813f023e0cec4534199817e02c409d80f703b5060605f80b10276076c07b928b01ba220c9638880803f007c0c0418b80ae0154957418180ae01540c040e180ae01540a4401f803e013405f80b10316076c0e980e106822312070c3a1252a03843178587092d062e026818b03860d0c404418b817e02c4092401fa516007a092c10f03b1007e031805700aa007c47b81250303052495787dc824b23ec031887d009a069402b869900b204943508f651fde1eec1808944824b0ac40318837024a0adc106885a82df0194479401f8b5e007a0a7d01d00b20c047f7401f803e00441e59022824f20fc8e8883a824b016402a931881c323a422588ec809b22f407088d711ca1a5402685f111c220cc06080b105b6016c02c80550466083442a82b9200e3f942e492408243124c9e540e1824217a447288d3251621ec34c86a30b2e038446d412380b201541194121809a0304058805900aa07e43438832809b013446b85eb11790136090804d018202fc858918706da1ac2090c1f9117a17b4469933b11c90136026928b10f5013632188db0b3218cc45e80b100220074419821924d217b4026866925321dfc4698895042103de2b0868281c3016c02c85a308a5037e1aa93872369037634b86991105035619e833f14d9034632b85e4815b0cf419f8a588157184c30c82a923dd02a615394ae811f2ecc1a28a6e811b18dc24c866080fb18d4a6c866080f70dac9cf4079a3ce4ff435840779fb600f689586e48013184c9f44007807a0794003806f1eae51b400480af00aa0b9c1cc933480d733b402ec33f1539013e1a194c080730d0c52a4035868a2f92004d027007a001c0f28f57006a002496440358b7e44ba004c00700723cd4003803d00de02d490885c52046425400487230b5e1b6489f825d2329002621f803507fa0e0c84a871f0769001e01e81e500aa0fec206808d022e017409d8069081e4694003828d24224acc2e285e90bd617542ec82fd227e043c17c8181009e01dc004807f04fa09e4070879d086e3c2405580a900d60e14808828f200101ae39387250dda1d0488b94bd0951002602a803d03ca01748d28007051a484495985d50bb217a408782f9011a045c0c0807707f604ec034840f0bd6013c89f825d05fa1714206800900d6413c81f8f3f065a0e12035c297052601ac88b86ef0da60e1480886d5200101de20c863c80d73e4c36a8f8e809f416c14b829320061b5480b400980ba001c14692112566079402a8efa800f0174003910703ca4db42f58009127e0662005c18f09f61e44a284009801201740f2803d000e4db42f4810f021644fc2ec85d50b8a441c17e830d081e051c005854d234a023408b8511031e04ec20683fb00aa18f4202841900d61e741c0804f01c210dc11b81250dd21bbc39886d328a201dc8208361206a3d6c7ff404f8bb2171417e818f02760fec585804f029e01dc06a8212809f11cc2f4913f04ba17140c7813b009e0fec1b0818b04c603dc27d812280d7009403f84f124ae14e2004c1e5007a001c9b685e9227e17642ea85eb220e0c34155800b0a9a4694207805d00d2015487686d504f61014047849102dd001e0468117000e06040f640078016153400385d90d6d001e02e91a5011a002c0c7840f0276051c1fd81e5122e4a9411391f705fa0314004806b08da01dc27d800701be049a03bc07701be0f6a03bc46d031e013c03c8f9f1f263e0c7c5865f00f612aa035c13b205e4024812847b031e13ec00380db1f89002e04681e500164a949b680768013043c0354007815a00240034077822e0602035d1cd238d002e02e803d03ca01542ea810b021e0be4349800b010210647a981ed220e0ccc0b1400b80d610dc09083fb081a02340a3805d0276103c8d285c50baa079408782f901c2034423783890306119c06e800b05fa3e12005c04f00f201dc373845f0da6002c1ec8f9b08763c3a03bc07700fa3c4203cc0792239119e0f282f90baa10121c4c3891e3210160428693073628521c4c43b08723c5a068c43701a23eec7e38693030e3c6a068cf3d0306034481d8077086e10f437c904b20820c7634981878a5a121c9c7412180d610dc207805d081a04842ec810f01c2416c81f843f1e7d04860f2818680d7103c0f2806b063a04841b091f7205d0d862ec905a863b0ab418e412180d604848d2805d028e023401e81e500aa053c0c3d1f72065053e17e813b022e0fec0f285c50baa176408782f90d263bec20c846b1e8e406c06f905700fa013c373845f0da603dc1c48f9e811f))) (q (q (ReplayFast.packedGroup 6 0x11d644f83db10363182229c1d31a1a0cf419f8c0521122aea1dac1d308a60ed2239c62f013e0a22237c6c91b6e198a229c16f0c5e114a1dac1d319da0ed4317846b86822f3a233c74b2495114e19d833f210e2a721dacced210e2a1a136c0010e7e46dc97f423b854e07d40ec91ec80c745dc031878e83a717dc0e98dd91bc6340c6ea8ddd09ba0ed46b78467047619247f68389255a378464586990b2e1b143b8923b03f20cf45fd8629059e09b211dc46709ba37746f18ddf0b2a1a542298de1047618cc95683d91915119e47582e107b6322a11dc7750d8a1e243b885ff247608ec11e81f90d822fea229cde31bbe1a546ee859509ba520c645949326710ed619d8d028713441432485a308ce4c420e9c5f708a6074c23585f30c923fb488292ad06ba117c1da8de7071238021dac001220a0d741af8fed0a9a192495683b51bde23bc6f98c8d082a165c1708699231613846f293b300f2434c19e8bfd0c5246f407390450e560a1a1dac46f0c924ab419683b488bf18742d1931126de424c22f842c88df0cb4706446b9bfe37ac70584dd08d6382420a846f1c0e19247f692ad0a9a324c28d891b0eb511be26e8e0b0b321a542378633255a0ff4649446f882a4fec2fe854d0f123e243ba82e1192511ae32194830be6168c7f69311220a242c849835d08bf00ac9a141d388a6074c19d8d7483a7114c2fb845f03a611ac2378fed0a9a0cec3de8d7a88df0eb419d8d7f1af64e346bc43278b2e105426e83ad1d1a49ac93a8749064e4c2a03bc41500ed074e22981d308d70cec6b841d38bee190c0e985a326224414233d09303b218f20e9c45f03a60cec229445f88a60cec6bb44538bee343468a8d091a0a13741d684531a224e9468244539a12341436e874b0f7243e48378d0f18c2168c98882e70897076434944198002295c1af940b058e52b2202c4db25ed0ff6a49882087b700049d443d985c24bea1c4c38919210ed664a83898d3221aa1c2c63321010e0e00086af214e1acc31982af25fa389a196c4dd27490c0631987a8851f009c9fc421fa64a49920ecd38f030e45e20e9cd7f264235e20c0d0930c7905be19e833b17c9053e2b0858b0f5104f619e8c0481bb14fc06e41279be6257c7054123a3324a7430492b881ef000482940dd8002156c3b2858b2875030e2b494d6817f194438c405582260152058c1d92595019632a86b080c716a4485405ba4821a8415887b906fa1db496f40598c4243a202bc79f28d1015600092b9126e0914277404b89f6458200fc00102264c02008c0ef257d0006000884b251620b483787b10e8a049c00080111095006e20a91c0802320ec032928b105a48c44214001802223ec008800120e6529494740018022183c008800100c6006c83787b10e8a4a3c031924b02dd006e10f887c8023007c06e8057003603dc02590730f621d1434b8011018602c402d80550fca430c1d084110926431499b854d0fda1abc2a0812280af006c27c928b003e004407b804b018602fc02b87fb1136047c02c89390aea493202cc7fb0a86074a00dc14f12660164413801b067e22e202cc14f003e1fec07b928b1136004402c805700aa15240c087490e8a1b243b48179051e17ac4ae821902790a3e486804b02be258a0c0c14f126624a4032924b1271053e945801f002203dc02580dd0fd61f5403287e50fda41bc3d887450dba053c2a487e103020eb43fc85ed0fe1053e3e7801b029d037600880dd00ae01540bc92ae83031ee43b687b70d92057e95b866528d10376196801fa516015402b8149034a004407b804b01ba24a40af893323a21d143b493e70afe24e42498541003e2434a1a896282bf0374494889b00aa015c0a481a501ee012c02d85110a9a15f43b4874509ea136489e895d0432057a06ec05500ae05240d280f70096016c06e85110a9a15f43b587b320de1c5c44040dd81ba0694000805b00b2015c02a937f204e3fbc7b28375203a236418084fb1105048e33784d28183136ca49401d823e3c0a008c0f70162030c008801d01821aac2de82111db60602060c0f701620004061812301824a9c16786ab030318bc0c040c1818202c42c0415f80b23fba00dc0bf003601940af828f00010d363a2924a84fb0b8410b834d060903de07b84c504fa151400f427d81ee1314a3292711b4503de94580f704fa20041c18889000207241c285470d56188c844887f27ea22442a6855b110a1ef44404385800203040589280870700040e48547018202c4355862d25010d8634a912084fb09f40b3832d8036004408a430d85724f2a0a7c33f0fad03de196830d01ee09f483787af0d320bf402d805900ae1fac3f284db1eca3fbc81382ff029e1f4427d86c52062164c898430d84fa000402b805500360044186432d84fa000402b8055003600443fd830da55e072408a42a982f24aa2147c35500090a362ca84db24e909f6000805700aa073c0a4426385d2169a11bc54b0d55074e00d8011027604520ccc6352769063e34a8635248106062698da2824b027c317828a81c318b49ad404d8a863b6a00fc5ed1b45000600f80010fca013405f80b1024a0382026c05500ae05240e18001009a0d0c4094001803e013400081810ff5062e3a48595244906060878343104d000600f81810002012c90a80f70fd50606000804b242a) (ReplayFast.packedGroup 6 0x115c6f64123824635fc6bb85f7009a087c6b786270d5615046ba84dd245243e48378d7908ae31da000c0011e0d1fe6000940a8feb00047a944ef800213ba06fc00101bd162e000858a8fe3000477d47ed8002536a3f5c00121e91f9600094d08fc3000477f47dd800252723ebc00126691f5600089588fa3000452b47cf800251d23e6c00128f11f1600093048f7f000471347bd80022e523cfc00118911e7600094868f2300047e447578002287a3a9c0012919191e000864680f3000403c4751800247823a0c00122651cf600094448e2b000438a473380024b52398c00125810b1e00082c68e5700049fe472780025062392c00119cd1c8e0008946838f00040e342a380020a8a0dac00103691c7e0008fd08cff000433f471980024dea38bc0011fa51bde000938486a300041a846ef80024a5a376c0011d251bae0008fd6895b000425646e9800231fa36dc0011de91b6600088508dab000479146d3800244b2351c00123c91a1e00089068c0f00043034675800246ba337c00123591466000913489570004869444380021e721fec0012115074e000908c81970004065413d800241d2016c0010059048e091804d027a45ec0e985f7027a048c02683430c4e1aac2a0917b27822ada091c13d024617dc1fe80351db6152c2b48fed0be50ff602685f702464e641fe8443024e380436e83410e9230243bb84aa88870ff409184250682087c5fd4425821e00042fb804d05d24c4c9d991390c0e18a490b80cb012a0a2c10381f9050e044c03884250db6164c1e44425878a07b4811937f16c90ff69f78001024601349cc8dff1bba17dc9d9913905d24c4c3148edb0c0e14649978e09082a40aa0e0c6430886092434791770672233435741238bee048c313908707fa048c2fb8627210e48540e94123884a04f41e285f7009a048c08783430cde2b02091c12303ae07046fa896d1bae0eb47de41c1838248546f141c183ae0eb47de834312d5048e17493130382048c6fd89ed1bea375c64781b1075a1a643df88d9275637e20e0c363263e23fc60886b082470ba498981370cea378c6ed89e9191622340d8811f0ed64f9c2be8f6f1e9a469c2a681c10246361a33ac3ad24d63dbc3a5874506821ee43b486750a9a41cc702945713e919d67f6903d09f640dc1fb92d12156070481d91992072482c6fe8415180619d470146838b2a11122d8c77f24d1117e3c3877e827b17dc026813d1aee519445f8d6f075a1a0c4eb81cd1ae615dc2d887431af21d5c3248fed220a485ca1d854d06c635d4927845f1af51a0e6b783ad09ee1d243bb86831ae61ae43e68d788d0716c46bc8fed220a15341b1808b18ed073600081cc895712ac33ac6430492018c357466f86862ad4558869710d5132e1b19180827b17dc0269465027a054409e85f7009a00d41a18edb15822ac429f83ad156e1efc36e8abd0e9244943bb8fdb157d05462a38ed5238a054209ec66f027907362b091810f520d9c0e384cb039912de00082e9276615848c0921706ce12dc0e689068cdf17dc2a38edb27dd197e3b694348c1f0d0c559460986ce3cb4359414f8002053a2fec5a9277d14f63a8923a8a731504941451985d205cc77c442fa7ce22343b544259bee48547054035a87200d454e43fd86862ad20e9c343158104f61a18aba815b12142178513005204c202ec55b0a6e32d429c404d83a617dc23b804c80b70004313864322ea51c42fe805b2106090c30390e51dfd016e3138643084a51c40fa82a722bd01362fb805b03a6013402e833f156501762a1833d0d5618a45fe404d8bee074c02e804d0a3202b427385690d663fb41af94bb027a14f2056c519009a01742fb805b015a496c1fe833f15822ac455a8abf07b6136c93586970b2e29cc3a182e10d891466026805d0bee016c0e991750bfa1464056800122ea190c8de88710f4a31fa2e0d0ab0bc9146600091750ab614fc8a0851909964ff2026c5f703a6172402688d1027b1214943404d83a617dc02e85c900b601342e0833d18122fec6038bff24360eb42cb84db0d2e2edc1709274809b013409e45c98a86471202ec05b0b920cec02e45fd8002032405b80c71dfd17262e0816f00b517060e9804d0bed161600086b306d621ba2aec4e7230215743d545818b2a1a6c9aa416182c214e22bbcd6f24d635ca296c597292514662ad858889573f6c70644a98002429c96044a7875a11ee7c684798ed21e5c0af405b83a6016c23c84778c4e43a202dcd151a1a074c689847b08f211dc630835b1f124ab42a6855b0ad218cc6858d070d2e016a23bd29300b22f3c23b8d1088f733b40e9847b08f112661d093030afd11ee949846a88f3343468a8d05043e340a23ac68f05d6457c863878e88a7000492d82cf0c4e190c33e84c309624ff48af43fd867e2aea1dac25b25ba0a9c358423f8b464f9210ec54f249643cc3a1816b047d074e0e9821d1a0a0cf419f8bfd21122aca10ec3b503a611d410e833d067e30248448ac0843b074c1da845308ea0cf419f821d1802422455b421d83a60cfc10e83db24364224405421d89ba0cfc19e821d08f21a6423d83fd180d11ee34c833f21122afc1fec59707f911e65db908914e5087626e833f0c42421c53986990d421ec43ac94930b2a2af4a63821d274d11d668a8d0909ba11d223bc9151679)) (q (ReplayFast.packedGroup 6 0x33bc19f8a9e9a0733ec67e833f155533fe69a833b1b3d330e35087b10ee64d4478f892d19860cec6c04cfb86860cec54b4a8986860cec5444cf795860d0c6c048f5959a21ac56e47d59b1e0d0c5674465a30215843d5819f11e904862a084e70ad21f54941409d8c5e0274023828b08ca0ac40904ced8726339e02383cc998f195c3fc4cc387560ea468b4cb59b8a32561a18b00992748ac273879e8db744e436d4c1b89c2524a454cd39139622a426d8c1a992334a469589c7114a138460dc11f25860e0a4cecbe917a6306c1a4899c9277150c49d4331a39a001435983310d611a1e1b383650d0d24ee1f384e71275323e72a811f141102460488d9299172ca419e8b1091ef23dc51e8345162531fe5bd90c916f115c635885710e5531de0e4854701f605fa630c4dd24e9312656f83431b3d30467f3826098131a6435087b10e8a394c27a912109b209c47404a8d951a0d0c5ff4a6594ca2a4c1a28bda94cb0cf419f8a6497cb2f94549834319f121f617d820710f930165178dc51ce215f492593991d5d300e26d94930f61300604d890c8afb06c42be4bff9b4e47446cc457d8afa04fc2a6811f00aa394c5fed24b1d0121f63ce887c97c3026c2ae4a6b97c22a6419e8a6a97c30cfc1a28be097f736241a18ac897e32bdc1a18dba97cb0cec19f8aa6976f16941f083b709da4bc20a9d0a70ab6361c02e815329012e560e18547245d2e264f282611b592d8e2ac815696bb156c59ed0a70d5e19643df4b0b950a463a55fc14914ce04e255ec69916612ade58d834116a924ee2b4893b23952a162598a8511f12ad62a6924e8ce719cc1be4ab18966131c39584a90aca50a409e4a8d95b247445724a8789024fc247cd18111f21ea2542c4c707ce46042b087a922921442539c6970d32331a533c0f902911ba617486e894b3067c3594a578d321a5466c48c58416024c145487f8c52231436046e98c0e09cca1f41b785d221fa0cec0b306be06dc0ce88b28cdb4ecc03c80b3038a1ba20cec19d06fa19b435a4a55a6ee107c902911894733f0c85f489f913e0d0419d8bdc944b510c6ce48a78b32105441f455d8aba229a50fc3dd092128561b3939e82471ab409149338d2a24ca48bc8b9122e2a9a4eec9dd14ce0cfc5ee49dd868a0cf454a496d868228e24b5c96314ce0d04554496386860d145f9495f89ce472c29a919d090a14420cdc19b238d257619e8cf68ad7347c69e924f1a91055e2b584e702ae4d7a4acc02909d22ef24aac6911449252e17d81130ddd251e0d1819f0a2125164a2834106762eca4a2cc5f067a2ed2094c129227924e611e8b14926f0beca378efc825304a43cf483f85c220fa499c6970d32330a494cb4b06762d72477c53f11dd246e4628284922f0d145f8490d921a0cec1a08be0921b2fdc19e8cfe921718ac874490797920cf463948ff89d60ff247dc34506862c5247bc33f067a28e22aec33b06822f6a1a9d3990ab90d461a9835111e7072c37448ef8d1a156c74f943a82570dac09548ed8f96455c475c6530859234e90e88d282030d8c9b1921d020123a607e811491cb0b2c27a42ef85de158c22b486786d2219a470c569233d236e36e90c31711236607d90be91af18b48d048d3844e0a7c142443988722d8a466d20d21c2134a465c599299d231699382868def0ff42cf86f6917f167ca5f44b1898612c406548bda1a203f240bc36b102d22e61a0834314c9229e5f8833d19f1227e5f9833d19f500e652a8039067e0d145e6489b805600641084891839e3c52446ce9123a239b22b5c4e70ad522261b58369036912d61a18a8c836b12d426480ca81eb06d4065860701e9221e00b820b007e4f5a442c34117b1220e00c91fa9077044410845e38bc6144241bc68d0bc2144a212c13d084a032a0b1c0fb02c504be7809489025e0002177c83b027a20da080c2ef02020cd218dc2ef26ca0d8c080c10106351d5e277875685e70bcc9c5488185ce21fe22182fa90fb1f14349487b89d21e7a438c0fb02290c46188902c90df06aca1a485b875a4d4225fc4bf1de521568e584e70fab4f1428645c1839249543ea93f481a7170406948518a9e437211dc6430c3a08ec8af48339fda20cc882484b85a64392421c33d181120fe11e92c490771594a1e423b8476018a3c2c14d27c50b8e2ca869d05c517fe3b887850bfd0b8e171886924d120de9d780ca9067068c9b9836c80d72a1c03547e58ca21ada21ec571019510ee1ba87e4887310f4419843b08723cba419d01f087e3cc221ecf33205210f4810482d86b601d4395446b8aca11aa413d3b902ca205e2b286b2902715c4542480b91a21814a134809a7724e7c0b24801a962125a3fdc36928511f86842910d0d6d162e328908488d7196c35b416f82de11ac67644578b161aba091c56508ae4fcc0e3404d809a037c091445785a6115a03cd3b300f1183e1aa938706fa4da40db81c70d61115e25581c723d5098e1aa941525c906461aa938705d2098c00282fb083e4ddc13981e7053a06ec0e581910fc20952212c1d10b2107065398345176d05462ad92e48247054402681231ae207048bd860e8383048c0a88de9009a17dc6f58d711be6115c3d887591baa0d0c1a08ab317fa18a421281c1253a37946f7926f1bcd054602685f7024637ac6b881510c1d115e83790f9191a) (ReplayFast.packedGroup 6 0x1ec43c387450ee648ec16181f921622e9c9cd94031b1621ac4b7924b13920cec690893b1a35362e19d8cff9a2e127c6964ba7867633fc4358d2483631adc3c681b116e3026c6ff41b18d321a843dc876d1b162e9c5ce81b1286a0cec2bf8b711692124c8588113021a125c8cd82070e3d362e35087b10f0e1dcc91d82c303f242c45e6c33b13b72d044358b3e8d6f1e3434c86a10f6e1b243d887731bea1adc4f089e524763f6c42f81f90742265c40089db10d6276235bc78d0bee1a643c68df50d6e026c5f08b598d321a843db87830f621dcc2cb923b10be07e46f98bf710b22fa45e6894b2806524c5f984dd176e2d6235bc6991bea1a843db87830d6e37146cc94031b8248a426e84db1b6624ec6d346b78d321a843db87830f621e1c3b9923b058607e417d86910d1e363ca018e091b0a1adc6cb4d858d421ec43a2886b2496362c49d8d848d6f1ee43b687b70d9236046cd9469256e0f9c319854d0c7a1ada704c6991822364c4358d829b1f367c4358d8e9beb1a843d887870ee62d6c91d81f921622d4c59d82c312730cf458a478d8f1a24e46fa8e07807237f6a4482e9216237f49ac4e0380c23fa47754e01947e0d1458a4dfd841e21c26fac20d1be9173e2cc821907a6173a49cc78d0c4a1a646f7936b1bfa4f247fd85e7254a3fbc49c889f043237fe19d8341162524e67a7821912722cea6fec6251bde4dac87783a10d421ec43a284f71add37be91f820d0e2e42c4938802b1bdb05f49eb422d85c24a6a039c22f045a3bac039900a918f1524938478d9bde1e3448b878d0d3237bc35087b10e8a231c6f68edb0a7e37e4925834315dd37e61a18ad89bdb37bc3c681d71b7533e688381ed2399231e34c86a10f621d144638d99249636cc553c53f1db5231e4f086990d421ee437981d7154e2f945ad90b1028235dc2f58dc1254a08647d5478d9bde33e4463855d0d321a843d8874521620ba485f815906821e3461048c79bde33e434c86a1118e1ec43a28edb0a863694925833b1a91369619d8d2e942f125c38f919a918f044c89c90b1040e007c086862926b60ba434c86a10f721db437987af0e1e1edc3c187b10e8a15f4274879f27324a946d2924b09ea3a9450b8b971d561a143449457043249a446383049b4b18a49ad8a0716fe398c73681b104323eac0bc8eda8afb043409a8f6527d647442be4cf98d3237bc35087b10e8a33e42ae8d9921620ba485f8159249636ca67ccdef0d321a843d887451bf233e41708d9911aa37b4103801f005237f42748edb0a8636cc26e86dd29264bec1d085931b82459c6d290ea9bfb27846d3813504c137b66fc8ded05f537e66cc924b17fe4e646d94def9bf237bc34c86a10f621dcc91d81f9216200e26fccdef0d321a843d88773247607e46fac2fb21620bac9eb803f22c937be34c8df523f207e48588def22ce37de34c8d6f10d637726fac6990d4237bc3d887732476459c6f9cb5303fe2fa44358be69bdf1a6435087b10ee648ec0fc82fb216237b617593d702fa3b6a5a9cb5510d62d4a400c801024937ae5dd8de9a4962efa6f3c73b18f1378604d8cfc91eb23d457f48bd917a04526efcd5d10d6348a24cc4991ab9377619d834117a133be5f3833d19dd1a962a386a494bb4f2c0c7849f1d71238620988e08da3151c0a746a5829e02f447c45df8c6a51a22e6c95507be1bba21ec57308790bfe26d869905fd172e94a83a12599040e09a813723b23f040818027018a177a1eacbc3264a2ee2161d1f90b2e4d440fc83a10e75086e1a18ade83330d0c1a08a5c80a341bc3d7870f06921edc36487830d3216641ea8199237e18d40c785cd0586014410d86d1034e1a9217fc59925f60f4c2e782ff21b1095e12b85ca9bb7136c97d4dd986860cec537463b86860d0452943d58b3218ec1ea85ca9b772a9c7db48c78c660d1c46349fb93f6388c8648e2c95f32ab40d88af8954f2a9c98a92bd1b752d763b28b5c917f166c45f484b8c4e212a416c355105901569428054840b0b3c1024dd5872242a26dbc54121c5368e1739432865700a483f40a9865602a26c3c2e71e0135fe2f39446866f031419b467f8d1a19fa497c623125d1f3691f87cc8e2f1c5c4a5473b88e61cec3614aa7954e25c40d88af69af7011c8b24d798b5e1a040264a97952e0cfca6a4a9795160cf452e4a6994d20d1419e8a9694d32f7c19f8a6899e7484c25a8cf28d0347d4340934c9aeb0d0419d89949adf34ec5f4833d19e134ee1a0833b17a534e64b78d0e94e329c41a28bb49a272fac1a28aa289330cec6ab8d0513a2087c7c681b10932348a4e4c33b0ee635044e48d291a763f6c0d89325074215fc9818d1898bf317c19f8a7099e7484c679457da2722844745857d198132467338cb7141206c43524bd595ba4744574499d99221a843d7870f0f6225142cb8bd5133a0cf4678896f19e526764ce8beb01822f325eacc910d421ebc38787b1128a0d0419d899d12de2f5267ecd1117ea0cf467e4d1186820cec5ef4d0f97d20d145504d0d956a2a7c1a28be6956b0d041a18a5a95572ad45fa834515552ad61a0834314d122a64568c6d1a7a22a455a838299231a5c34c937d0676319a512c54702a633fc648833b119228942a68382992332446324d0b951221ac8ea4d099b1a0cec6914d059a660cec6ce4a899512))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc59a859707923f6c0fc83a10e762cbc2228b2c813b0144353809d0f62320c3a29295294231ea04ec5970d4e0f243d881f90ee61e1c7ed8c7b074211146f3405180a2027415d8e0686971c2c54f4301a326144a15dc051013a069e1068d7b252903860d48af880a302743c6805101c2069c15d82d7114a0d044bb42bb8d321a843db87830c5a0aeca01939b26b60c041a5830f093e128c4f487df252a0eec38b430189264c242f483008697288c25189f08603288c24f89fc857718b434c86a10f6e1b249ad898905760dc433342bb8926127c2518981261225fa0d3c0e100a21e344be81a705ae265c15bc2b92015069e04e862d26b601443ed87d912fa03840b3809d0d321a843dc876d0f6e1b244ef81a70cce198415a82c10c6e06ce2bf90c5030a06ca0d3c493093e128c4ec930913ad0386028809d0f1a27940708341134d03864f2820d21620cec4e940518f1a0c0415b80e105ae229402841538696069c1b940518f1a038416b8301056e054c04e86990d421edc36487b10e8a01442fa900b057620ac58d8b170e160e0c1ef8b190ac20e9c46d4051813a054c3c680510bd21a92028c09d02a60c0415b80e10bd2151c02882bb06a61aaa028cb1d00a22c821a9c18f125216f485842b78602054c04e878d0d320d4c15b86a50682309c439871707da2d8c8908c40856f1e34180835308c20b5c8058c11056e30d2230c34116490d4e180809d0f1a1a6435087b10e8a083494a90b106760e8427b8d348603054c04e878d0d321a843db86c90f06038416b84610d6e500c1a986db0bea20d415c83010cc520d65f488590e2e0fb45b1912117d91b6e2f4900b05722fca35bc09d02a620d438b80290d6e20d436846b7826a09845ab446191c61c5c014846111c61b42230c135171103860a980e10139054e04e878d02a6118416b86b70db6229615f900a8db7054c04e846116e11ade3c68c0088c348fc1069295021a1c5c858833b02260e341c883b900e22ef47758c11168601846834153813a1e3434c86a10f6e1e0c0a9809b180206c4a01846089830fb45de44618136227c2f48e0302dd0e7e10482fa86a7304480582b917d506c658a833d1675054e0a9923f041a4a5438b82fb071a25520a9c6991822172c6c94011824a0044239409d8f1a06c40a9809d0d321a843db86c906a6325414582bf0686198c56c86332876448457743538d321a843d887451b32235492584f51b662ffc26c84c1232e2f9417490b102b622d43f5428b8686292204ec6990d421ec43b9923b03f2054c0d8878d013a1a6435087b10ee648ec0fc90b120d9027685880391a16151404e916482a7054c145835321121572145c39f06a6054c14581b10a8e1e3434c86a10f5e1d3c3db86c90f061ec43ac833b1b4a2d244568d1f2736500c24e8d5b009a0f7c58588a886a742c467c82e922720a2c1cf815303621a6435087b70d921e0c3d8874506820d4c15f94030cc618cc23091d10f523022230cc211cda081c3ce85e50732007a1a9cb7f249647445cb835317190e7e0a9828b03621e3434c86a10f621d14738833b1abe492c8e88eaf12b63a52161c98310d626020a9c6990d421ec43b9923b03f242c4145878d0f0e0e7c23082bf02a60b0c16b900a82a71e34145839f0d321a843db87830f621dcc91d81f921621184a0181b10a8e1d1419d86b710d6492c69081531a351ade19d878d0d321a843d7874f0f6e1b243d88759114a34c43688a2488c31a6435087b10f0e24341618ba6873f1a6435087b10ee648ec0fc90b10f0e0e7c1618dfe873f1a645e6428b83621e3434c86a10f6e1e0c1458dc516b6500c1cf8dc087bf156c1c1439f91aa278434c86a10f6e1b241c1856121ae09846d3428b8f1a1a6435087b10ee648ec0fc90b105f60b7c14587b70f0607fc1ef940305d61a3c3488fdb0742165c3c3839f0e762d646bc8d6e873f1a6435087b10f5e1c3c3b98fdb07421e1c661804d073e21ac4b78d851b050e7e4648cf11b36007c1f0839f08261b948d98633063e44042f243df8d421ec43b98fdb074248ec0fc85970f0e363c39d8bf685171a843d887731fb60e8491d81f90b2e1e1c5a98b3b0e7624e20d8c1b103ae36ec0d886990d421ec43b9923b03f242c401c8d0b291218bc8b2803f05124c3c14541b18f1a1a6435087b70f061ec43b986b703620f7c49d8a2f17c2288450389092736500c2518549013e18bc2498a2b067601349148461092e273c26c838f077e043436d493b8d321a843d887870ee648ec0fc90b112760b0c6ba493b8d322e9c9cd833b139a127c4e243df931648ec0fc833b216225ea0d8c78d0bee06c435b86990d421ebc38787b10f0e1dcc1fd893b01362f842cb923b1fb6470c42f81fb03f208041d082fb0d220b7c34790a3133a1e8c6fb84370a920ecc7ea894b07be0e7c210833b17ad24ee3c681b10d6e1a64350893b121215247ea89532736124c24b83b71393252c103801e92a71ee43b68e711d7a48a4a2b84dd0676153475780551abd242634c86a10f6e1e0c4a982bf2736500c19d86990d421ee43b686f30f621d1452e89091c7e272468f4a5d8d321a843dc876d0de61ec43a28a5d093e24f46a989c985d2044c43e857c92a71a6435087b90eda1bcc3d8874512a63af419d8c051abd24ee3c686990d421ee43b687b70f06) (ReplayFast.packedGroup 6 0xbdc5698adb07a62aca101c49f00ab0dc49e540358d32077410183df05fe014435087b10e8a085402a8d130696343c01a83450e121c2c5f3434b8d421ec43a28aa1153a1c241a5437389320dca02ac2150d321a843d88745041a18b402a859b0b860e8427b91d50c5a08342cd85c305d20444385918c80ab1edc3c1842100a9085634c86a10f6e1e0c3d88745042912663c088fb2806258a10ac5e9042a01566d6805516ad1186106923f252a0bec1dc83c10ddd0e0e6cf8d9b28062d5217fc20307be17b40ee85e708c2344c34c86a10f5e1d3c3db8783070600d417f896a88c31a6435087b10e8a2a9c048842109ea364a210c7b70f061ec43a2869908c10bde2cc93f684d7165c3b987a324760b7c135409185ee02421eac745041a4a5485883a109ee4752101c1dd0d321a843d8874508421a6435087b1040601443a283d51b261256088810b09ee0e843e643d58406077434c820d0d421ec43a291d107a911868e883839ae2366c2e78b548407118434c86a10f621dcc1c181dd1a721a6423086a10f621dcc1c182030bed0e0e6b98da71fc6364a101c1dd08c21a641c186a10f62080c35087b90eda1ec43ac896f1b2e44a46ca85411db511861ef86990d421edc3c185ed08c236b45ab85e900a9118634c86a10f6e1e0c3d88745042b474410a44219a26474468743df83ba1a6435087b10ee60f7c6d3853d19e50f7e34c86a10f621d145ff86990d421ec43b9923b12de07e41ead0b123a90e0e35087b1154625bc5504373947e2ab4a018aa885eb0bd41228353867250fc7e141b387761bba06dc62b1245023635087b90eda1edc364816700a204ec04d8c0102de023425186610cce06c42bf863901b60ae44298857036508d64ae8bee842f33d419e8bec842b17b46cf8b550bd2500c6cd42038e8a080c6cc8da71aee1c246c442038e8a1dcc10186810aed080e6c0892d1ae10776087805080ef0eb403b405f829e44e4a614055a80636a2028c05100aa3214a0d805100aa3214a09805100aa3214a10805100aa1a9c3d890b1041a32dc66d93252112329a02ac05100aa278c02f83411349017e028805513c6017c1a1897280bf017c19d89d080bf1fdc34c86a10f621d1450490b1041a081c00f8a2d24964c9450d89ff0a86056427684210a750156028805500be2aaa0a9c0451e6d017e02a805100be33ec02f80550d320144858820d06862b7447a912125262bca02fc05500a2340c02886990d421ec402a8745216208341058dc31b3a04548e8924b264a03ec6d58db50a72363202ac05100aa017c688805f00aa1a6402882e9216242fc0ac8341184a448461f405f80aa1a6435087b10e8a014402f820d252a42c419d83a1023313dc699405f86a6014402a86990d420cec02f8153174a3b2408c8d5c82a701440a9809f0c5e152419d87b90eda1ec43b98f8d1e3e0e8402681dd27c2126417490b103f2081c00f82030b65054e5c18d051cf604668588113021a4e6c1038493142d017e02886990d420d4c02a833b0f761c6c3db870502322e944a7894d1c8239bc4a88ec91aba0afc9cd90b102a6128424a81f9040e007c893823921fe0e0410a821700be137c36f411980a21a6435087b10ee604649928d09216207e42d9868521fd046602886990d421ec41b980550f761c6c3d7874f0f6e1c143b9891d123e341473d8e1905d242c408982bf273607e4103801f02a6418492082350472128424a849d0b6e16cc1c08e75042a085c02f868510fa046437c85011ca90dce5c1932516e90d4e76a80550676014434c86a10f721db437987b10e8a1dcc24c913905d242c40fc8207003e080c2d98e6f0afa44849cc8eac84071ec43a280510b261a1427a8c91277e395202ac69900a2080c5fa805505ae01445af82b71b9d015602a8de10c4a4d6a02ac0551b85080e34c80510406370c2e58d9c840701441018dcf0d321a843db86c90f621dcc6ce93251f1a36341d0880103f216cc342930c840701441018def1b85080e028869900ab1a843d88d9d264a459c6c6405180a201544d582030682264a101c05100aa26ac4bc8203137a0dcc15f818f13724e6c1a989b70c5a4d6c2f489b5094626b2101c05100aa26ac1018373868625a21a9c6a70f621e1c3b9859707923f6c0fc83a10e7626c499289ae8407014402a89ab1bde0d4c4db405580a20154101863b00a20154538820380aa01441b9838304060d0416b88a51791080e10183410d4e1ec45dd916707a90e0e1a08b1086e701540288b2b176a0dcc64382d7056d0dce5958bb50e26320c101c62526d6251202ac055034e014402a820305770d0c6ec8a0f14f9080e02a80510d4e1ec43b9809d2162317a04ec1f9041a48ec641405580a21a9c3d8874500aa18b46f7923f252a1c5c1d083bb07724d6c26684f7205a32c46f88c9a80ab027435387b70d921ec43ac80510576080c02a837319ba222c15f939b031e198c2498cd90c662d749ad83830f52332c317854d1982493c65143738d4e1ec43c387450ee6165c1e48fdb03f20e84858873b06e632a464d82bf2736492c0c78493193e2d746524373a64a0cec63242038c524d6c02ac6a70f721db43d8874506a632cc669945706761534636805504050d4e35387b10f0e1dcc2cb83c91fb607e41d090b10e760cec632932518c50aee35387b10f0e)) (q (ReplayFast.packedGroup 6 0x1a6435087b10e8a125446391d48387014401a806b010e02340e1826f118e44e417486270bce285475384b10d321a843db87830e0a1ec43a2834312d625b42e58599043249a40fc935284df231c0cc41c380a201ac04688c70b6d0236043806b00a202340e181b1836200e20e1c1c30ef622e20e1c1c301350236046806b010e422494991d504371a6489084b8811b014401a806b02220ba489c862727663b6c50a821b22b6181c1db84590bd602341434087810e077401c81dd00d609bc315808700a200d414b82e922721a6468786a10f621edc3a287830b960dcc10782090b364b4c43d8732852f014413781dd010e00d403586990d421edc3c187050f6238043a28d0f227218ac2f38a150b96485c4b581f9096215f2137c1dd010e00e40ee8087046b1a643b389168363459c035408780a201ac08780870b6e1a6435087b10e8a04a624a91d4810f014401a806b021e021c094810f0d321a843d887b70f5e1d143c1870f03622f94088830516b506c608786990d421ec43b9923b03f243fc26e90b1046a1504a5c412991921a6435087b723aa1e0c17481110706042c0b88128810f014401a806b021e1a6435087b1010e06c211acaa5067e33d2043c6990d421ec494980870469086e94993b305d2285490b92e1019612c404c845c810f4a4c35087b1069a165c3c38aa5119e0cfc0438cf483631e1c4648d990b2e021c8ea41298f3e00b427382f4810f4ecc50a92170c4e181c39e84b10cfa026431986bf050d01ae01a869900a201ac0438b95025206c40cc86a106860d043d8834d14c106c6028803500d6021c5ca86991a1e343442d81b1122d04a606e806a810f00d4028806b010e04a408783d50d321a8419d87b70d920d0c106826f052e11841ce8a9882531a6404386a10f621edc01a806b07aa086c09486c90ee61ea431983df283e1f5402f86a908dd0f7e65a8663057e0a2a1eac03500a20ebc0354129868604a456c43af8ac20f5405c81bd098a0eba1eac561096e52021d7c73f0d7246042b081cd21721194a268946873b48fc174811102160bd43e2879f0be90a5e3d485610c66198c33082b10926235c051858e84df14fc2ac90b112bd08d61a68db2820b0414288421b80a200d45ca806a840708d419d888482531dec8ea408d848a16b4399406b806a1a64046906f0f6201ac094874500a20d0c1a08ab50072298c3ff82e904061e040cc886b2496245c53086250b96139c1078215a17e056c38a8692825301ac046809b094241bc3d887450d320cec1a08ddd1a762f64925820317ae24342a1927080d7023483787b70e5e1ec43a2871d0d3201440ee8129067608343168343042a01ac54485cb19ed01ae1a1820d0c5a080c035906d0b96312210acad70b962a42035c62d041a179c2d088d30bda08540358a8a842b17b4106862d0222172c0858a4315661f3424d83a10f8d04a60ee8035011a41bc3d7870f0f621a6402883430222085409484bf10d60f7a10ac69909320ba489c84f902762fec4068a4119ee4d448fc81fb24ce0ec41d284d90d12137c0c6810b04321e7c56541298d3212641a1906f0f621d143b9821502520e7210ac343042904a6273811105d244e43bd8a49025241bc3db8783075e2bf210ac21b15b2085455d421b852e21ac5594217a05a19ec80540f5836a03d2046c0510436021c04681b18d3200e468786a122720ba43d887450222042c27a87152785023634c80870136086c0d886a10f6e1e0c3d887450e3a35bc67782171802500c44f85e902de02341d3849d17de111c13793ca842f35bc2f6816f24e20e9c2a186dd042d021e0ee821b0d321a841ea87b080d74f5c035808727050f4e8b686072206032a10dc1dd006a1a6402886a10f621edc3a28783043636245f282e9022236641a68db307a608546bb43d396b6235427383af025237021d7c599292e49a2182c2e911aa042c27a84d90d0a1a243cf8dc1043249a4434830484371a648fc81f92162342a10ac3a709ed00d601a81dd0aed00d60ee83d3006a01441d782150d321a843d8833b0e8a1084385821a884318b410691d10b9612d210dc6990d421edc3c1821b068633dc521939b2806127456d85e91565085601a83af03ba01442f685e70d321a843d8862d041a1d1410a91d10b9633ca1d7c3d320fa09740ee8699006a1a843d8874506860ebc546896f10d62b121d7c03503ba0f4c06e86990d421ec43c38343067633dc56c8ad310222b542cb935123f2138420a87a307460ebc17281e087a7014421081dd07a614ec2bb45cba272044408584f70e2a4ba22bbc6990aee00d229dc6990d421ec43a2853b0b6f48fc088810b0f9a0eec016929305e90f4e1e986990d421ec48ea896f19e515f62cc94668a7317a45e7442180a200d421081dd0a721a642bbc6a10f621d141a183410332474452f453ba3aa474467945398d321a843d887450222042c3e683a109ee14e425fc34319ee2b5c52184bf043514e62f685e7042912fe24f939a8943026c6fb8be088431a640ee84210933342c5f2442183ba0f4e3bd83d287bf2fc41018cb487a71a6435087b10e8a2a321cec54b1db50a5e8fa892d158507868e186e523660a5c0f043719a5a0d2e4358d1c85ff25bc68c42f7865613bc31f87f5073a00b20e1c1c3097d085634c86a10f6e1e0c1a18adb1486) (ReplayFast.packedGroup 6 0x1b403780eb06fd0a8e15183750d61108607781d5018a0b62101c2fb0d22166c1019165034e004c00c804722a6036c064837f06f21f7431e420385f60bac85891870222080c266808d81b602341dd80750e45101e1cc90af2915064e0a48193259500f601e923a87c71dcc3a2923b09ea2462079c0bd198e1abc245863c819303cc8a2401d93222e4c59c801d16ed02de05b90b52501000e064800287bf27d46fd8fe704c232621eac0fd1b0d0f1e74b8a31073b047c66f43839cb2047c65d40df96ee10545cd4003800617d485380dd0bee069c90d80df2912069c385825900ea10c47fd87f90fa240ac0e885fb06fe40cc3569142862327ac646811f1bc9065e3be874282d70cfc5a84003873a000c0b5837b01de07540cb86b282d70e7452a835f06b6066c1ba81371f2a3edc7b28383062205ac560438394263a3c0d58aec862303a4251902d0706515423f926c81d328a408f8cd680070de41bf900b06ba0d7c85a81d5070603a481683111dd61ab432d90310b8a17642eb846d26fe3fbc0019026873b28dc4b28ea307b63f9c1308cea8193032493f893f040603ac088806e801350ac94a862d041a00249d090b125ba0a220facb03067e3582004d2950c5a083404682cd254e0f1c1c78043274242c400440c9832207d481680c91c0a2bec7358e8f12923564762905f09b61f449a6819b1d7e3e54485814d1d5103260c880c90946127c0268d151bc6023442141f5950e0e0a064c93f0322383c5878ceb12ca3a8c73f8d6d0fa2136c34f82e103363e540a68eb703ea3b34064890b205a126c72741f58b2e532a064c4cd070618ac04680c908fa120c0fa902b206617ec7fd438385324b9c1bf43738bca18f43cd869105f50c169ef86668577122c1f88db70ae90a4e24583f1004a1fe2030cdd10386018210dc3e70a22143c2a684d921e243f20e1c96107b6070a0f9c2fb008a42820e1c21b12c207cc14981c2852f0f9c4aa850f05f613ac77e42938f5215848c08a8526660d7c2c784eb02620a2e1f1872684df178418b41c38436070a0f9c21b146a3a844b083db19d22c3473e808b0a9a07ca0e1cb0d14aa070a12bc34724f649a211ac6ad0c79086e586833f032235aa08cccb71706086473a40619ba204640304203839e2afc92441198bee2c344b081190e4a080a08cc5f7161a39f47068ea109b6080c93f924909ea1d2439c81190be9080e7068ed31d86128c81684cd011a0d1462d41199da6258438590a706be3934163849d074e080c223409da046480c84f92d11dd60ffc8134061961a2ebc7068a351da617dc73e806102323934315809d20f63b0a101c08918b5046624e811883e74b940e1c33f1ad506ce85a92e68363293419f8b4c813b128c0d5809c831f5244a344141899a40b208cc3a7080e1cb427b409d8afe1dac378814080fb470403e863504ad017e2b0858480a30494239829d03e500d601a8051190a0774a10405180a2027402f8118813b00d40ee81b1013a48541a18a78813b4df49638c7c80bf151402f408da47e083494a82fb022206ca028c03500a2046404e808d021e16dc0c7409d806a014404686a70f62043c0c782bb0ee60274858418d92de29e2046c08d0319046635387b10e8a046401a805103ba063424a81b198f60d0c53b418f9bb2317a08cc1dd006a04620c6c63b14e1046608c8343030b29d453e821f14ed046663c8c83043e31ea046c09b1289021e6328c6d043e318a02acc15184a30cc3848c06806b015401a81dd1555015601a869900a2077402a808d0b6e042c08887cd0742021c35087b10e8a0cec08c412980fe490a046c1dd006a023467d808d006a01540ee805106862bfc56e8a4d02221a6435087af0e1e1ec43a287731f1a0ec41d28add10460ba434c813b17aa492c8e884f515e61a1434484df0a8216cc0fd818d021608646498b04811b014401a81dd1b861a64681811116be1a843d887af0ee61d143878d9d1f1a0ec41d28d9d05d2237446f813b23a213d426c86850d12137c2d981fb031a042c10c879f1b910156028803503ba1a6402a86a10f621d140468343092a2b72046c055006a077434c86a10f620d0c5668aff264a2b7202ac055006a1a6402880879b3a1a843d88745092901ae24f9469286a4adc333857b0526061437d4055806a363434c8dc310d6367201ac699006a01ac04386a10f6e1b240948055031e1514046834303624194249918e811b00d4043808d00d601540c78545068620940a741b18ffe053a0c7c055036204a404680870d321e041a188af031e4f2c1a0896b14c617a4251943880ab014401a806b0a9211040d88129011a021c04d8c010d321a843db878306760d041018dff00aa500c2518539113d06c609481b1046a00e20d8c051006a01ac0438699025206c42a48d6f0d421ec43c3877306760d042ae884f26a248ec93383b1074a137426f8bd711c207820d8c5490882026a094c6990d421ec43a2806b00a206c40ee85b7025106c6035862f006a023404381dd0362475434c86a10f6e0d0c19d8be520da086c8fa846f0c6a01349678a9483630774035862f006a023404381b120f60d0c34c86a10f6e1b243d887450ef632d45f883df051618d457e939b09460134967924b15dd06c60ee80870d321a843d887730a7a37e2046c1c30362070c028806b011a))) (q (q (ReplayFast.packedGroup 6 0x96a02ac003013a15241e285bf013a000c2a483c5243603cc38b839121824e84023871f0e2a179c08781350a8e150c35490b102f208a4055837f255e19ec0b692af080201540398402813b028404e92711db6453c44d82ad0099028604e865d06de49c4355914f0cee19a4313804d1de217cc2e285db046602845b28fdd1dde40fc8068dcb0536035c162409d87ea000c210820d0bce151c354921b0312066c968813907ee46ec33e809b018e1ad41ba92cb026e4abc04e816c8313000c087800307ea1084106921b1fce0be40b98179217a0dfc957867b0311108635490ee87eb000c026817926520dfa1a7ca6923f22992156cef107ea0fc212fc11f04bd06ee3958672815302a4513849d13f104e68559201112d03ee0f682ad0f9503ce89c80748153126c2518a00800701b40014009a0be393c73f8ee91d89000e0798003001203ec054861d069d02a607980a92912000c00482cf0ce242c49e881ba81f703cc00180090152522430e92a906fe0bec858867127a203ea054c13901e60024001861d01520d3e1bc8195069e4882054c2cf015104e60798003027200220ddc6e30f9617ca09cd2a901520dfa07dc68f0c2902a61699489008a0be41088115015203ec85e91fe81e7000c00491c50c3a03cc8c382fb21621a3c17682eb0222504439181390396073c0dd86470c263b5c215854a82731874954837f0ce24f4407840f3a38a187421081cb039e06ec022810b02720de407985f3285e16e432386150c8a1a8a079c61d0c8203cc98841398c3a0b3c33880f10106079c79b86d302721c8a210c61d25520dfc1bd8045021619c4078808303ce47fc79b872306a204e6214889681e704e433e400981e6002400185f70bde1084a2940f38006002417d85f70c3e0bac08882ed28a61c7ca6385f48013002407982e9008a045407d90bc888f42ac2eb889681e7064400440ef81de4f52078c6150c2e021407b4009801217dc2de820d0412000c2f785f501e2194430a90c706f103c600180ef23fe17dc054c20d22e61f2a004c00301e202a42fb85f5291208341be90c7001102a600191ff015103c61bf800323fe17dc2fa9157041208343f88192815317dc2fa80098ca21f2a001c0091fd203c4858800901e202a4a44825901e6461c00184470e021124790837923c64dfc588897704c22c72224cd7b0cee19ec87792030099101e89191e306f9100e4c6897b130a263c4c48979130e16641709288871f0e3c59185991641100676f8fe108023f7a1fac48b23110e3e5938b1d16262c4458d89330633300c35040f381e2461c004800306fe0dec17d8d7b05a619dc3388c810d221a3c8b290ef003217cc2f280f307e102a607880030d82516405482fa81e30024a3680f08337179c90040f1801203c40229489042216e447440f18632066c0048003041a082c31485f30d5603c48de85d111d10dde8ad8ef1009903c62c380f1216a1e54267434f8b0e1eb218cc19b0012000c16983750cee19c40e0d08f0d69066e0018009008a0be41bf84472552045449b80291bfa19ec1ea85e707ea4abc0c4cef102db266419e89c28287165ca67413988924f62004c06d001102862018ee28013000c004918705f61a44088813906fe0de40e5843501524dfc36080a11e422c9c58e9215163504e600490b10006461ca08811105f60bac39182ed059e19dc338867b224604e40a481bb06ea224c0a184ab02da3b741f590ef0be505b6778838f031100260e08379001206440cd4009808a000c0e0837906fe072c0b6800926fe0be485f88f680130be4085804506fe072c1bc925b041a081c00484430be6192c2d284070bc905b60f2910705564db41a7825b0bce176410891bd0c520a1c367887e8287050c0b641c180060b3c0e0814306ed081602290ad0d261fac2cf82108383000c1678465040a05240b6c375063205b40e04139827248f2232c0030cf60b3c02283d52405100e7f884031fe90f562df82a280ab3b8c7f984011fe90026314925b059e1b543a0828712361b3c8de400380da000c00483d506de018423286a70f621d142fb85f50b3610845ea80db068a0152232c3d50bee17d42cd944f0012108602388e887ab00242fb85b9041e23a21e5c20d0bed0cc65048a2d14364edc4ff42a391860f2a11ac79b220e0de2068c36f00c1000e0688fe90005080e3d8874509ee2a5a0d9c355066102de19f83451329000e00185f70bea166c0689489088e069c1ea8dfd00ea096423282fb22ca080c3488019008e00fc49186a9016e16440e8858905460de407983f1046902de17d8691016e3c841bc837f086a06cc9bf8b16816f108415892af06f60a8405b83f106e63bc431990f7248227ca22cc0b508b111962fb820f01a217d42cd88e888b303140ea40d180da0022025cff91eca40c479a9027205a012c811400988ca0de422c80d10bee023408882fb0d1e42c48c3800900ea10ea232c0d105f611641ba81cb0bee1a3c34885f501e6023405188d71059023608882fb05d642c48c3808c88b303448c38293957e0dea068c5f708b2072c49f846506f208342fa85b9220e03442eb82930d5d0346068882c88cb11640e585f70bea08341ba942905b111662fb820d06ef24fc0c9cabf03260dda223cfe705ce07ca220c47f053106ce85a81b301d70fc4778406d8076) (ReplayFast.packedGroup 6 0x145c73841b98c6208da0cdc65304d106562b4942709de46ac215860b0f2106265708e611a6e3874a678e58826f39fca698cea825f1d141f184f5123d03e6211917c80db01b472640ef9aba0cf462740e59ce2492c75740e3875a39fa050cb0f067e35b2036ce7d1d9e1a0c765400180da000202ac3990a1d000602a80010142486c1548eda814301548c383cb0141035e41c8847109207f441e40a1a4360152046c07f01063fe442e40558002015404680a10bee08340869295247e074c087894b071a2ef2050d25b0cd90236000805501e619b40798001011a1c5c02a81d3021e01542fa8029098102362fb805501e619b4000c00100aa0284a2f808d24fe0b9c6c381f309d6143c0cd8ee0811b0154050800101ae073c0df808c81af0284000805506f60d64670808d85ce517c8c38d8711d207cc01083172432166c41b808d0abe0b1a050c00100aa028406b80e506fe074403c40d7832a0282054c2ed0261028605083cb014203cc000805505f2011405480d70be902a60798725126d028600080a100aa17dc0d3923f0e49028617d869100020154050837f2222143c05485f4814303cc17d868f0d22000402a80a105420b6405987250f52158483388e90a26006467140a18002460402a409d938e06ac545403194760cfc594400180aa00c48c3945f013a081c106800124b6038c2f940018062461c04e820d040e0004317805505ce517c8ad80a10f8a038c4a181f31dc1028603f80a12459038e17381710e46066c09740db909a04da050c085015e02f49ab845c813b486c018408d85ce44fc87d89368063000401880a101ca0154046809d06fe036c16e80790986038c22e40d581aa3dac54d40db80aa000401880a106f2036c072d139248e01d206dc1d51fd902860ca80318bea000401880db010601fc89c807524ae028206dc055011a000406d804505f2035c2fb40318002023422080f901de0b7401886c7008a039422e40f9802601fc042913900ea117491f87b481cb0e343da83f3041a4de2018c2dd00aa0bec34882eb03be00c4088872307d20a6422e80e50ff103be046800100aa0fbc14c80db0d8e011417c80ef040e083409b915b288103be17c80450d8e0fbc14c80f928de24dc15187bd0f3e11742738507216e052431080ee81b70bec0ef80db0bed02360008055037202340c4837f06f20a6c0eac6ad109615c20c4c1b9011a062402a40f985f2074c102869301f222fa046c1b9011a17d20dcd13900ea504491f85f6811b015404681d505f6011411a81b9004e522413386710c961fb20eac0550d220bb45de81d5039601e20eac68f06fe0dec3388372811b0154000808d008a06e410485f6811b015417d869105da2ef404685f683730be43e2879f02165262050d13900ea18bc916400180aa0004173945f230e02841cc81b912864d9c47481f3214906e6000945f014224fc0cdc2e711d207cc13740a180aa0004a2f893f022a00840974031a2ca00649b383f301421432000c031000217d2018c1d500020154141859b0062011417c8209041a488c064403180aa075417d8691033642c41418001006204440dc83ed282e1bbc94a80748373075402a828305f61a440cd859b0bca0ab417d8691053e0dea018c2eb216216bc26681b922ca069c01f93d1240600c2141c0010bed075600085f5000201540ea810b02220a0c17c82c322720f2c03a42c38f3e074c2fb4283822242c417d82eb05861c8c041807f050601d2161c2fb0d2201541f6837f055b4444287429f8d5a142a0eac055000206e42fb92950b3603cc07e88e903a601145de90b10bb64dfc47b400180020b3c90d81d4825f0b9c097429ba2221442133c7bd0bc9077e0238edc83ab00040cac2d300aa0b3c0798078800301541bc81d5032a461ca2f82e721f604b41ab8001248e077ca47419586fe07540e58055032a504403c419586fe072c1bc819500aa44e417483512162042c888826705360fbc1f483fd0be50a6e2888eed091e159c32291bd1471099e8a892390a2107561bc837f032a075405783db04cd000618b81e512620002133c1b900aa0de41bf819508b2444485a87a50cea07bc9bf80c328ba480c21c425ba12600a45de419b853e22da0c4c2d300f105e65648acd14b62b4448a8a7481bf037c5d7416da166526209cc693277e23fa09bc5a30191039e4c582c31321035e104859b01934b4c43d802c8153175c3d440a1818e419a04ec6270d561144204867c80ab0154001810f1fd101560508055000617040548549013a16fc1dd9431129502a60018055021e170426680d7019202a481640d780aa000c05085f70b7e43040879187026a16ec8eb92ae819327d44f5921513d90286001810f013a02848c3820d24350286001809d0f82035c05040319dd640b47ec8ffb1e6a3fbc13380308143000c05088751fce027494a805520463d941ef902d01920c4487b86a1255e1ec405187451e6a474421f8dd681af028490140c993d227cc4fa89ef12fe4ef44cc40a1813a000c02a80a10392151c9fa84810e164a9c06484d101ce31dc0bf80dd253e209a050c00300aa13342a49147013b01542fb40739c1e378c24f8e0480ab027402a838d091a503c1f8405580aa49c404e916f0789015604e80030d52150c2a493a1078a015410682cf0d824eb4307937510c2)) (q (ReplayFast.packedGroup 6 0x17b414980d500020fec03e429385da0bac347869108ea514c14c83c10be907ae5d08bad16722d445c98b8714a22ebc5cd859909b621420aec15d00720bec02281f902ee3cdc10881eb0f1e161a101d1d30a7905762f8815d007200041fd829301aa01f649986a10f621edc3a287870f061b241018a9714d62774534924b23a201f2149c90b05f601142ce80fd052505762f880d500720bec022800107f624cc0ae851508421a843d887b70f0e1e0c3648a6b152e27745348203242a01f62cc807c88430bec10480750b6505760ae82fb0a9616f43554315828e5072149c62b285e10820aec2930072000403a82fb28de0c5429f815d112224da18ac29305f6226ca37807521521faa149c03900ea0bec022829310e2045418a80ff0a6d0a4e00081cf249249fc2f6829306ba0d7c9bc9448862b00e400082fb04121c2c44183150bda164218ac59d0c3e163418a84fd11d911664d08c47185a2f041168bd8869f07fc1a740b7816e259a115d2ab04560aac22c41ad9d7e2c0c0d68dc6897f07fc30b84be8c732f2c62b8be329261dfca014617900e3f32307d24b1855182e5e58c571896063c60c4605857218d433187970f321e1c3b7947d280631d22fdd3bd1a4516462c880d48bdf00d413445e1970e2ddc5d68ba925ea2e4a0f8c22903da07c43c745db973a2dbc4358b7c82d705ac52845cf967e2d245a08b4b25ea2d0a2e5c59510a11706593833d16a116ee15c9240883b2b445818b0d15da46c457041778bda00020aec55b0a4616ec062863102ba10740bb87308b7716ec302943a8b7714fc2ad816106be1aca0c7c6350b32063a22cc45906f916d610782090b6716743fa45899d86162451a4189831239f22d0caef10d62b1a235cbbf043230f2063c4b91461031606280c706be11aa2c8c9330d421ec43d787450eb21c3c2c883f50b42492c2d7ce7b082a386a2c8c9330d421edc36487830f621d1453488f7152e2774a0186350b2237a22d6c89922ad0fd61fa8a0b143a274c979897487eb24cc2d083f52496395a1fac4e107ea14840a68a4f150208b458345a19d0e474472f45918cc60ae447b458d8c3e1f2c8fe91ff218e02d435a908f06f9161e2c380d48b1335ac7508ce9161a1e1475a458792660d3a02bc057286916165ec833f14c515fe9ba91fc8afb39ac1d68e3c86031ea42b083008af7150c42a457781721b421cbc5a30ca245642f2839709e11286328934f274e1ac412184a0869335ac08e8a3506923a8202ed0a700b915c626d859724e9159e6448d911b5e34046dc8dd11b420c9e34f8326863b188c2d193a7063a531a02ec55b0a7e52dc02e455f99ba28bc08f8e9481c3038455c4137826e28da074c0e91d1d15661c18a0c8883220ca448440892b12545cf453b88da170a268cb091d3a3acc1818ec089832b848e88aec878718ac34786ef0786170a156c7a90ac24ecc327866b00ea1efa151c4d109824d2c27a87490eee0ab429d8350824f408c151812688df190c237915e8a8b359c6a28d271ac24bd469b453d9d3a39e49358e4a81c7038c727453b875a12fa0c4ce790b3206221e2cdc71b9a36446d792f51b4100261e2804d099a002218ac6190c2619548fe41a1862a0684359448591de1d943fa4157890a055a29ccd671a4e34dc3418d608a4f52241e54337866e066c065450f9b8e32246e68d911b4234046dc84f7875a165434e82e118c113ae27590d4897326fc4ea82e1097113465fc8c891b9a364468080911b72374434e88a689830cec69b44bf8b6a47c42ca8ece897326fc5018a331426283434e84b78b2a136c93b44b5875a20a21cec39d1d2d12ae31a94ce894748fc38a44a18aca0db224ed085221a1ac224dcebf1d8639ac9c993a489330ab46e3449586860cec54d448d9832315c614868318a1019612990c700c9120e8f6858d0d6110a621486530c2511fe497803f28d511f631182850c32185400c88ea88df45c4357446d87261b2a232c6a10f621d143b991f923a63a64723926b1ce911469c590d105e5112699e86a0888316b496b40f981ee03e401644398a4e1aba215d1d117f9108e7248e9b24d639da210c0f708120a3c349440981ee00b444c86130c32195412943e987d2357a201c651274e2d9c3584401860633021fccd2b10d6346a061c56901862964a40423b8c8608ec35743f78b2a0f7a1fac4f51a690fce2ca949287df15746b7821f05850fa6692886b1a690f8e503921514210f7e26e86e0855b0cec6b0426984d20ab45fc43cba6b209547e142ad84d20ab20d4c9e703522aba12ac0c504aa50fa1d5cd37067636821d4cdd1067635aa1d3c3e712a90e4669b808b1a89077e8ea81df17c908d611a8a36871b37441a18b0c80130024151903a86e70dcc1ab435186a2349a1bdc399215e0fe21bac0b302c90dce19e83411a010d664f3833b13a90d5e5f1833b17f10d4619d8d908623374c19d8d6c85bb16a407cd47301f10b165f08d6f19fa07f4161cddd19dd0ab61a18a6c837b3cb40de42a99cd639fc24f8e1c850b50b414242a3854639cc1d383ab1c890a8e1d483ab1c390a7e6b0829b867a3142039d05f00e50a66a29861f0e3e02aa141c53f264509be48b8d0d043e06660cc8d0e84d30d141a08aae835306ac0d48dbe846b33ac08f8ea283bf087c54441d5a78a41a419a41bf9cf6) (ReplayFast.packedGroup 6 0x1f435b81b10892508c02d81b107ea11f403e86b70892145423ac9330b1a18bc87484748a2b0cfc56e447d8d6e0004230807c889324cc2c884490a2a11f437880868a2b164449986dd08fb4a4c3404449889234ca1fac07d00b606c4342907d12661bcc37c83f50d361a843d887b70f5e1e0c38785150ab6095c19f847d15f9095e2cc82572955145635087b10e8a145421543f580b606c403e86b720fa20c40e786850de61be406e83f48df324cc19f88f48de701f402d86b7036220c40e7868520fa24cc31685230de60fd437c86a10f621d148e8924b19791be635087b10f6e1d143c191d124963a0ca018e868d9b41bc99e940287eb24cc32086a10f6e1e0c1fa94030d990fd649986a10f5e1c3c3d887590e8a397c2d783f48de724cc08e86a105c21ec43d787450e1e046492591d11d09046608c8c8f06111a1683e89330d0a1b7422486f1258e319a378c6a10f621edc3c186f11ab64c9469046f18b32500c69284451abd112622486e08dbb34cc6ae8d231ac64bd46a04685926618b429186a10f621edc3a287830dba1a14370cd3518ca500c69846dd9a6647446a041b182d6016c03e893303621a843d887b90eb21db4370862f21d21b745a38b43147a44a45a246e192661a843db86c90b9e24cc35087b10dbb1d1419f86cb23a229122e7cb4f168e2d345a585df167d06c6018807d0d6e41f402d81b1018a24cc36e85cf0c72165c28a855b0a7e058420986cb0dc211145b946e187b2136c8e08b908dbb06c431685230db60b8436e867907b20cfc525467989ba19e236ecb8316f62e045bc84e125f51b6e5a086838d0643fa363cd451ad6358469b91b11a4d1ade02d864b806a1252322c111021653343e644ab950633ac65584ab19a1134630b8589089a223c3ae84d08c2f359c63a844d1ad5063e7658ecd1d7e3b1c66f818f1c8916c65a8833b16c108a611492a5182d138e44784e2848f26ec6668a7f048e3312226c597112a16c2217c33f0c2d07063148001237a1b5426481c10ebd091e0d5842e80b701f412391750c86457c36a805b092907c65d68b93170e12dc5bb405b80fa091c226915f00b61adc49981f10d8e18ec322864a8dab0d3c000464592661912325c64b19351b3e597821f16591b1e1a389330d8e1b3c35087b1067e11f2369c86b0d422dac5b987b109b65022367c6cb0d421ebc38794ab0d9b0cfc56d46cb867e290a363c63920de1ec43d787450e1e52ac44641f180fa091c226805b03e21b1c49982ff8d4221ac17f87b083e301f4226824700b61adc04381f1168234c410c8fee8d8f1adc35fcd2f242a34f235bc643041a167479488968d471a8c352833f15da2c2497a8ad0851b3b4475180e305191a9619f8b028d470cfc570469b8c8e18ea2c6c6a10f721db43d7870f0f6e1b243d8833f08fa1634580447da64a2b1423e8aca8b1b0b848518ac914922bdc40f8afd0c2e241409d806a88fb1654060424780fa113412385f08783273c99289c4848f188c91f820d0b3a16cca2985f507820ee414286ef048e1fd204ecd171a6a34b404e9434889b01f423e844d046e1634347c1f50d1241ac210833f15ea294457d8aed16122a0c2a7859505c2524c3ba87110eb65004a5545cb884241ac73c8e6b15c232ec72c85cb1cc11a2654d8d511a8a356410e8d368b1b01f423e844d046e1a2423ac45312661a843d88475067e16342ca868b2926485453c468b89ba136c571458da42a2b9a23ac33f15aa29dc569847515b5114e49986a10f621d143ac83038856398c72e8ad90606394a11bc6230b6608da226c47d00fa188c76d86430a96114c22685f309761632226c20d112e1134a29468988fa24cc340c6a10f621ee43a287590eda1a04342c4f50d0713748b546819a5634a454591291a5919a669792c71a7916ce10694cd28a514e623085f488fb01f43b0847d0b6619a441881cf0a7219ac25cc4b90ce732ec672868319550e0e1c18a0c89730b84210906b09720e0c3398e351c9649cc925467385c20eb439085950cdb0cfc5844383884239e472c8b8707061a2c10c86cd061119ae2108e7317523b1c74b8cdf1462086417091d1073a1d0c38783088cd312542d9c47d00fa16cc327c001106211ac2f8464b90d61902323c6410c8b21ac19f8a748c830cfc53b41cf8002073c924927f06ba0d7c163813d0ac6163a28ac2e10d421ec428a833f10d61a843d885a115961374a04451585c20cfc56a8ad30a2a2b6a211c7450846397c23a8e568c770cfc53e4639867e292230bcafd15ca4a6c4b842438d1e11bc121878e8b6711f43b081de8b1b19f4164846e88fb01f43b0820d0b3a11f412182470b1a164623080008b1b0834a29923f0b1a0bb423786d90be9163610682fa8b0f1d5486445379396346c547886f1a9d1456270940888eb165460d446ba2be190c1a7c35d06be06d48de415d9a9234f486489ce80fb01f423a834f02ba0352210c42119921a6c67244218d3a1a7c74e434f88ee17c20aec15d00fa1084499869110c60b7c47b8a65069e24cc7f786a108d61ec445887a304d64fb227ecc2918322f2c62b8c3718b60eb434e857088eb035403e8475126623dc35087b114ca0d3c54b886b12de303223ac15d00fa108623a85f085332f2c62b869d0c710a4e5bf924b172d01f603e82f902b901f60ae80390002)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba2172c6990d0108766328c6918ce0874537424b8496334c6658a7d19660874660424b8d3219a419f8ad9242a2b920f5c193016e00c42d186230ca218540f680d30bca0f9435790770d61000e2f48003006a03ee328812301f64be20c9c0b7006207ac00081930eca2ac40e84193806202dc0f58193039e033c19f88151006518c40c4193816e41f40188181214e10c40b181eb000217a47f3907d0496064c19f81e10526191c34b8a7885271a6435088f50a5a1ec20f0c68b15a6138456a4193a0fa064c12686970d421ec40f0896f18c9078634b819707f247e49a8820103c10936694821f1a3107863c3859704ba13844b787a31146345c172841507460782125c24b067e2b245778a7d15fe2b944b8841505c2047c91983211e81092e6978c6d263a206a0c0d07d0b46188c32893a7298e148c3588187030107ae250803482d7058419f8af7159229f45728971093e1a64170811f218a48dc91941619aa631b45498d1f139e41bc0d5865f0f7104de2cb8c1a818b20bc3e98261108102de0188039000217ac06a803900ea0004018816b016e1f441af8137018a331a09bc7d106be0004357856d105a031603481cb259502de0f58137006200e40b5814311ee29a4125835f14ca2a5c535821f036215040b086af0a9a02dc062885f00fa2eca05bc699122a02dc87f858509b6135c52f41618c661ab43e4816108261b943c487b320de404c350424b94d21acca1486b1091e15bc31986a70f621edc3c386c9152e2994535821f1f1a1b94331866103620e8420982b10926117433a837c848f1a5c55e41eb806200e403a8001156207440b580d483a3156c25781d1095105ae0b5813714ca2a5c47b8a6903d61a5c34c8c67067e29e20f5c6a110be1ec43a2896f0c1d06c60bc8345067e2f420c9c6db0d2e2d0a0c4cadf12de2baa0b5c0310072050e2f48000826f00e403a8001006217142d18651274e1ac42a681a306ba019403b882d0aea12942f4814321ae06249318413030e10d431e840b032605ac09b937f08764abc5068a131462280c9ff83ad0f25064e03a88f726fe0ac421d92af27fe064c182849f138a0cf44cd419394e62804505886b145d0626a4482528287000403481cb032501de32885a300ed019632886b1274e168c03a8001214e1c9c2ad802700560f8420385e4804f168c8f48065049a47bc01384f08247111c2fb40c58d2e32fc4d984d714f101f619f833d14a501de1f284870c36179202dcb47147a135c4bd403180fa016c35b8831018a18a41678177051a18cc32687ed006201dc0c481230cd6050c23b85890b96223c2688749048d050e21081431976332467491b11955050e1708143111e11343a4853c828739f47508ecf09b6050a0c4c421175207ac59c8b5125260b840f840778062108402d807d0d6e03140bb8831059e0a3432687ed0c6618a483e8aa720d601dc091866b031206c444785970e921e841708247a3a233220d8c11d1d9e0b840a1c2190b2a46a2091c6171ac101de5bb8b9b17522ebc03b8b8680631adc418807d018a0b3c146864d0fda18cc0bb862900b624cc091803102861a843d887b70eb206c423b824b048e223c6658cd3080229f2123c24719a9092e49986a10f5e1c3c3db87830f621d643a2824b111e0c0a125c2e112660464229949f23a23a620d8c9330d421edc0d881c1111e18ea0e0ccdb196e087c65341b192660b8435087b70f5e1c3c0d8888f085d06c649986a10f5e1c3c3db87830f621d1408c845f0495050e4998831059e0a3431981770c5200040a181c1036211dc34141b18362021a146c6d528b107060bb8d2f18ca34c469488c1043207e436081ed1fdd050e6998d5d1ac631c410f86a11a461edc25d8783237a18cca4f40318246016c499807d0d6e03140bb82cf0c5200040a1847503821b2c1468477097619e48de863305260b84018428d926618e436782e10da507065a48b41168e2d0c51e821f043a2cfc23b8b44828724cc5c18ba5169a2eac5c78b370b2a0c62091c05b126601f406286b7059e18a4418800120fa2a9ca3d81c10bda18cc091828d07ea11f4255814309c64c746518a7d19b2332c2cc8dbc828732cc6578c9b195a050c53b44ab8d421ec43db84ab0e8a223c21544ab8f6e1ebc3c1888f0e1e095c736447d9266047417086a10f621edc3d787450f061c3c08c842b08bf527c4358e4687eb24cc1fa845f0cf211d414982e1165a28ec59894cf166511d62cb859917450a4e36287a10e86223c149445f97022de45218b6911962dea1facb83174a2dd45d592f5171d0a36499818d036204746338c6518da46c463141b18d421edc3c18197111e53146ad41979bbe34ca0c6cb4916822d349e78b3e818b01f40c680c508fa065c351862f21d21a3a0cbc54525261a22062c18d0842016c0d886b7106201f483e80c5039e03440cb83f50cd612e42ad853f02c2104c33982e108be0a342248e9d1f9a101222fce791cfe1126450845f28050fd60cb862d0a4641ac210866d0b320c242558cc886130b8410c85992352524c31a8711046a0c220cbcd6718ea351469b8d6d2806065c8e8418d8b1a01f402d86b703620fd422489330c8211d4350833f031a1ec223ac1b100b60fd423e807d0d6e11242c684750c8324cc35087b7067e19043c18adb28062b7a2c6c05b07ea) (ReplayFast.packedGroup 6 0x3f2a02dc46b0475010e11d846f22be190c0218eda802f000c00b800100de01841f385e902c6016c011808300fe02140b480f3019e08940c2913d1dda18bc26c937105120a1c31981f905624974331812f0f2d016e0018017000201841f3806f00b617a440987d10ff20d7c25e8069039607bc208837f14ce0e841df83b705620b1c13386ef05f607e453586331f72299202dc05b0026008408a405b8006005c000806107ce01bc09081631026016c1d381cf01b615cc21e809901a9016e0018017000201841f3806f0242058c409805b074e073c06d8573087a026403e405b80b60b8434c8003002e000403083e700de04840b185e910260e9c0e780db0ae610f404c833d067e2a5c5328a69032a298202dc003002e000403083e7034a01bc090805b13aa2a6c6ac8d371aa206ac925874d0dea04fc08b821a80b7000c00b800100c20f9c0d2806f0242058c2f48813074e073c2a68573087a016c06d8099037201f206dc3e70ca2188411f94610b56036a0dcc1b9013318bc1638098837329a434c809d10be299204cd1dd0132425c1da416386ba50a204ecbd722422f4a030c5f100de005c001883100c21f441ae800106be12b40b1862b077a041c04e90ef041e1c8c2cf93cd072a106c386819f80d210420b1c94102c5018603085f0832b165c1ef4139a2422d12030c01700de242c04e8061034e29aa054c54d04ad01861b780a900c204e433686350b3205ae19f8af514a22a0c570816189ba0b8434e8219235104e66b38b5118ea34dc6a89403069a1dfa054c0a902721a9c3d887b7067e1d143c1816102d6492c57886cd14f505ae9258a4682c3290c56d940314ed04e635387b1067e1d1456e924b15e502a605081390d4e1ec43db87450f06492c0544139968a352c3668c6881531b845a040a19a9a34cc1b08d62813b005c000806f077a242c001883101a2167411b945305ba083c377813880df005c0008003032a027496780a1002e000c04e806f000206541f381a5015205844098959085a06140b581c2830b168c328861b26e105ae19f8af515c205ac58141619536356469b8d271ac227540d593250ed250d204ec01700de065400180a9013a068c19f8acf15be087c58040a980020f9c0d28813119a4a1c2a586ab0152004c012816901e60f3489e84110d220bec13f814706fd02a600083e7250e204c46687d10ff201a40e581ef08220dfc5338047059a099c32881b8813b005c0008003032a0f9c04e84e70ad2509c28986b3100a067c054409d8006005c000819507ce0694037809d030a1a6435087b10f6e1ee419f87450d921db4125924b0b41027600083e7034a021c0b0906f0f721db404e41cf8d664bbc288835f25a604c204ec699013a43fc1a584dd0a6d06962b080d102d214420d1cd251abe087c69a419580de17c20c9ca491486087c52040d180021ea48c08561055e0d7c09e858f22220a2a047c635082a127c478406f802e0004001806f0bd220c406881630a964a9c04780d48313105422440df975a2ce45a88baf170e2e6c06f8b270d3a166426e883e811f005c00180010bd220c403780d102c6152c953808f14d5041e175839e811f000c00b806f106203440b1854b020e4a9c4ee8a690d9a01f603e808e830331c46358c630bbe31ba0b1c4e70ad2509c35982af0cb60c2c24487ee820f000c00b806f0a964a9c47b40d18002187c2ce86ab0a96139c2b486930d660bac1768107032a1b64107945280df017491f807480bb46041af87a9055e00042b0813d0b1e074c9ca4017802e1252018c5a30ca2100c9b8401780ba000c01a85a30ca2100c2f293710bd21f2c44b80d10062058c153836d01660b6c0c0825323fa005c037823283030834a27844f11ad058e1f68651192e168c3f285030d261e4410783c281a30fb43288910816f19140d3405d807214e42f8403180622cec19f8a3e80630cec1a18a3c800700c405b80031fda44143248edb0346010c1b694110519010e31480b505920a9c48d828708aa19f2001c0b70062000c0218495000207ac2f492930d8e0cfc20e40438086000c05b803120d61a2419f849515da2a0c570800100ba0b8434f85e9161a07d42cb87a70e9613d2049d06b1d6a39849d28e3480bb188c32894c7274e1ac4243835f0ae9010e05b803120fa060402187650ab601742548001098e0742021c00320d600c405b907d0302010c24a80d102c60cfc0498af515c205ae1968ad082c734dc69393a51ac105365d78b3917262e1c5cd832716ed024e0188163016e0604853907d0862010c0018be51d962c0c7588e4512ae073c0a684151fce28c41ce8f40808718b410685e9254e35fc9d083b505120a140498042800700c405b800303c24a4c0b58a730d421ec40c4833f07d105ae01880b7000608740f09293032605ac0438185867e06120b5c03506de1a6435087b70f721b243b6816b034a0cfc149824b043e136c562424b9586057c56b41a58d421ee43b687b70d9209349638d1719fe34b4a1a81a51dcd05ae3dc876d0f6e1b240b5813b04960cfc57b881f103a01ac564424b8f621d1469791d11a79087601880b703c207ae3118651298e10e435541e18062000c0c981eb04960b9410e833f03c229fc53c86970d4209ac3d8421d843a31aa172c24b0d321a843d882e5067e07841358515242a)) (q (ReplayFast.packedGroup 6 0x2cfc5a38b4500871664047401780660024418800100ba17b400b80a100860cf45e492311881010e0218017067a02ac5dc9231181d02ae19e85f901560ca44368bc5187a311c34c906f093e4f2c86287b7056a0b042a985510d921b9c2e39468815702ac1b08bbe815741bc3d887b70f5e1ee43a286c90e1e1db4a558347249630e4a34927d256d02860048001006620c402e85ed002e028419e8c2681430cf460f8c0b177641bc3db86c928d218cc3e5889703b2120a00bc043000217b400b8d6501333554044cbdd277a348200bc0010bda026400b83611a9d005e04484dd002d026634a8bd31a6a33fc1864089a1f21ec43db87450d9213cc1d094530afe1f2c31986630cc20ae45ec849f17a101865e98d171a6a4ef4696405d800211ac29c404380860144021805d067a0d8458f405d867a2c6a021cb4b16820d845a2403380060024418805d021e4d6c30f89330c4a18b4019806100860214044833d1789022603e86a70f621ebc3ac870f05c20cf44d18c13187a30c487383212745021619e8c5280fb0cf46114043808601f408e8085177232a431a85ba810b16640428bc9199e08f420a92e2810b470419e8415177d01f603e86cd05960f62021c0431936386c3668e1880fb41bc3d8833d0e8a4744619404380860cf45dd404380e61b342cc8e571cbe010c6134073867a3092030c83100ba4d6c30f862d0c4a00cc0308d2118c6348c3668d2480c320c402e935b0c3e18b431280331266018469f92c71a6101869ad86250c3e012c030811d18d2006c6394061a6b6187c31286a10f620184366806fa42a350a030c74524963532025cd331a6a1b34632403380660144025833d1631014619e8b20809724cc0258c8b0cf20b8419e92fb1645012e5c18b1b165e2dec5bc859900871054270883e80672d345a58b3f169e006c5a240319a4e34dc6a88d61065a35aa015cb2916921a644ed40098006043c004401797ae346c9de8d468013000c00491670056005c7f691051066204c2b9836d016a0a840ed8019116604340b240198c92018200bc017000607740049167003208a42878031276610c419d806e8063143c19d86c680570064001800922ce005c0ee8ed526b60ab4025802b1fda44142b2836d16ce0a842f58fe926fd00ae00480031daa006400b81dd005600c40118083002601fc0b489350ffa22747d688770422097a015c0170006077400491670032021476a849901be08a4015889b04b20bec16f84fd0e7e12fc0ff84310ee23f3c037870f047a0d22018c01700060774004916700323b544a581f905450066001800922ce005c0ee862524e2239c2f38717045200ac0148019070217b47f48031041a37b2018ceeb1fde4cac06f825920564dfc11782311ff6444c7ec821703c60a540b2813107aa03642348f951eca408c01988648013005c00181dd0062002402188e700e60dcc4e4817109d20142039c1dd11ce0eac1d4849920d601044e492f707421b0c1cd889900a30be40284043800615242f4870b0c5648b438b83bb252a0102004c0030062005c0ee804300e6239c004807d011227241b9408987ce256203ec3ab07520d4424c906b274901ce0218003002e077403e8073010b159c6e34073802e000c0ee8073067622ea039c0170062429c021800326b618c42a389c90b4a17dc1f084570aca1baca14865905561792025cb51029a2ea2021c0030062005c0ee8043062217a403981408087000c00b81dd0a8e4a9c1b940318be2000c00b81dd0a720dca00bc0030096005c00180430b46194420180310bca325c1f68716808717c400180170b3a50bc0e9861f0a721c5c021825b015501f68c085770f55005e00180170097459c8ba861d0c8608ec4e482430b52009e44c8612802f000c00b85a30ca2100c64b85e502460f841f289c9004d01062d8831105ae0adc1ab40178006005c02040438b660b7438b40178be2000c00b82290b3a50bc30f85390e2e0b5c0158029003210a49bf8135229601c488a83b9016a02cc076840b04a615d402540418be250bc38b8029026a14e46ff894516ae09844be401780064d6c30f85f08007000c00b804100fa030c021407da766504403c80b311e5010e021864a80c317ac9dd4043802e11bc8af8043054e1b8a020c01700064ecc02084e70ad252d47f686b300c2000423b835f0bda52ec05691aa80c3000c0618041802e010403085eb00010186001801700823fb42b9910506da0a9c371864a8083005c04494110112000400b800300f217b416984c90132021402091dd109618cc03e80610cda1a942ca816a80c32f8c6b38b5118ea3584030949e80fb02840678a65067a2a5c03e8a6914c21a641708194819f0cfc050c8f701421a9c3db8783019e1c4c1a28a92819f2ecc5ee949f17b5010600b8089000603442a58edb01aa005c044800300f20b4c00084c9013217b4068854b1db601040c98179152e087c5324041802e0224001807905a60004264809901a217b411593b30862152c76d833f0082021c34c818d152e299443581b08133187491040898086192a042d489076901be6938d6716a231d46a88d6b043210547f54043802e1874237915f0c86010c15082a70f9619f425d85f28083349c6b38b5118ea2a6c6a88d6b1ac201045f14061a39e201a020c089082a08640ff8f250082) (ReplayFast.packedGroup 6 0x1ec40ff87730a2e474c6b1405180a22d3c5a58b131f622d3201bc003002e1f04844803718da0cf45e140378006005c3e090890d3200dc19e8c3b2242308201bc6a70f621d140504033989a0cf46ad401ba51a19ba00bc0090002000c019810f0bd6006c00480170066016c03c806b011e00dc0e086a70f621edc3dc87730d921db47ed8123075a0d3464f4037811e005c019805b00f21a6435087af0e1e1edc36487b10f0e002400d800300d6204c000816307f600dc10f8f8d07620e9405580b505c2428c0618517238643fc0fd84d909ba137c45b8e331206003e0078735082e18cc3ce93708187087c8908e30816b448468d40aba2422db201bc6990d421ec407980ab1a2e23f470989011c32165c28b9351292600dc0fd83b281571a6435087b90eda1ebc38787b70d921ec43c3875902be068c49089251cbe39ec0df892704fa16bc2cb9351006e07ec8d9949307460c9427280cd0a3d023e00b803300b6002400d806b011e32c410f8ca0811f006c019830f0012005c02d807900d613e434c86a7023a1ec4170808f264a38ac0ca8e3a811f1a6435387af0e1e0b8485187b10f0e1d643b98b7d1cd2385472d89131cce165c28b8fdb082a524c01b81fb074646cc37284e50d7a0c7c19286370ec648d428f811b0aad01ae35387b70f721b243b681210d3201ac04780ab224238b2055c6a70f6e1b243dc876d0f621d14072408f9ce2057c70b4079801200041f38813030a2564216406b927a398c6a98ea51c6e1a8419e84dd0f6231143ac878700d63aec9d18415064a146c332860080d700041f38651063a51842e6405b8036000c00480170066000403b86a70f621edc3dc86c90eda016c03580790246087c4b78c9c80f332fc06c406b8d4e1ee43b687af0e9e1c3c3db86c90f62059c34c8079022e0b84851806b043e48548908e1e80d70dbc047806b02be38448648e12811f395c50590c91cbd01e634c811d00f24c944b78e2080f3394472d81371ccd016e00080770d4e1ee43b687af0e9e1edc36487b10eb20484055805b018601e41a392350abe057c4fd40798d661ac42a68633242a390ca348e2280ef19449d386b100ee41da02dc699061e3a2c6a98ea50d42047c27087af246a1d3c1a3925309fd00ce00b80090002000c418812f021e023c01993b300f2016c05a80b3019e021c0e080db0b2e0f2438981f901aa04665dd821f1771036e52b8cb31996336465186a109ba1ec497d875906464e8a067c003001204bc418803300f20b4c9b48347016a000402d80b32766005c087808f0d321a843d88773019e036c34c86a10f5e1c3c3d8877305c252ac19e8119043e38bc0ca8e468233308c0a08e7481b7065c92c923b027e027206ac62907a5033e34c86a10f5e1c3c3d88745014252ac736924b1d5502866a4924b1a5d00ce0018009002e04bc087808f003624cc00088310d421ec43ac8033010e0284067833d01aa087c06d40d5977632bc64d8cad08d6153c92781c0819f330490a8cb28143036466940339266043c00088310d421ebc3a7870f0f621dcc3db80a1019e045c170833d01aa00cc3148edb08d60b3c08c923b111e07e43199045069e05ec3af411787f2045c1e0821f2192346208bcd292192271a067c7450856030e5038e5d2192394a050c0a1023a0b8406740a181560b84061408f802e006c047869900560b840048001106204bc00180a1276601e402d80b501661a843d8877302620cf408b8b831636050691d813f8c5207e41e9413196fe2e5c5d2847507bd04be00b85f0824732e40af8c9a82433374669815f194503362a685530aa21cc406686de823b1a641b840e582be039208bc86b16e60fdc5b640f38f721db43db86c9170a057c5b440dba42a327206cccb110d6328206ac2e110d6485471283f71c3d01ae3f3806b13ed033e067886b1c720fdc71540cf940a39447328f5881873a2c75c929b144102ae0ae8d528143023c49986a10f5e1d3c2ed80e701421b4c63f40a1972e43245c6408f8d9e2cd200dc01700120004001935b24aa1b4400d81631562429c95a85650dd60194021c5eb0c61006e001801700363b542f8401b8006002400b8043011e000492a86d11266151c9ad81c9014250dc262819d238a4ad42a685630ea60d1c35087b10f5e1dcc3a287590e1e006c055924b015a0474665941f193d02b617094ab060e286408f8e8281570cf40198bba8037006c9258b9916da507c5cb40a18006002400b8043011e495436886a70f621d1447289331ce2108c65c408f8002495436889330a8e023c26291c5256a065c350854d0f621dcc3ac80a10ad6496404e40a196922d0459f832d1689023e6af8d431a4a34d497a8d648087005c32e85f08067308460e8c2311620fca00bc009000217a4004800108c2005a00dcb7917062da49278b7a802f005c0198009003605dc021808f067a3152047c33d120e316461393071881010e0bb801b1aca1a546b48d251a9e34d42cc841509ba1a843d887590f0e4cc428d401b80360144021833d18462f149188c3c80870cf404780a117822f1c5dc8043177d028683786cd01331ec41a68c3e811f30943668bba80a3014419e8b1116362c7c9838b228037023c04c801b0d9a028415c8bde803731a4631801b18e1028634a86cd279644246ab404b809634c2047cb4d1696))) (q (q (ReplayFast.packedGroup 6 0x33a48d88cc880971084170804b1d9e3b1c7e68e9d0ae239e2025c2e108420864025859900ca0cf427e40659ce63a5c1ce84db0565012e7268ecb1d4212dc73e40379cd63afc7618e8f0afa1012007c01b0056000c004800f0b92022c19e848c8067006c015800300122ce45a88bad17520b8434e803300a207c2019c02b0036000c00485430d56202c2f0401b8056006c00180090a861aac00781770c3e01942e0402b8036000c00485430d56012c03585c900a200ac01b89330d421ebc38787b10ee600cc23281ff00de07045dc941f177501be03783470cee0de2037d4ab1346528c6184033926603bc019833d0b32308461780c1178500de49986a10f621dcc0cb86bf24b23f6c5e883ad17a500ae01b802a80d7012c2f8405d9abe347c6a993bd17b5012e001801b001e00242a186ab0c3e01440bb800107f60174025806b120e0cf41708c5518b2309c6ed8c3480d7017449986a10f721db43d7874f0e1e1edc36487b1067a01ac0378073178a177c5dc4073867a24cc366827d065201f44d18c13186251a495b9435023e136c2808555035e524c1c5821280df24cc5e389a5010a08b4619406b92661162025c9330d421edc364804b00de060403580730d9a0222039c5fb17bd01ae0358d5480bb24cc35087b70d9200dc2e7405191a215a40ab4037867a0e3a00dc01b06e500c600180090a8649c4020401b800600242a18035238a17c430f929c801f0374004c003021e003c0048001000600c42a487c121121f0c03a8037003601cc835829f00a201742cb833d1796312c62189a9186e0b84047407382c6204c039843d0e6101ce865810d101101465a88d371aa22f8c6b5925908ce1de200dc1630392005c8538565003500de0078003006242242a487c322ce1f0401b805100b601742cb807300ee317475b8ceb1da2026492c40778b2e0cf462184dd053101ce5938bb11f622eb202ec33d18b5016e19e8c2880a32d4402d8be2806f2ea47638c511d96181476640318012000403985eb0006002401b8051001e01742c88073006201dc4958079121d01de2c8800100ee01e46558e351c7a39147268a0305c213742cb808f1c52204c20c408f8d3e161a03cc079011e0cb424d932508f23b4a047c09d1d6d01e675f8eb11d963b3424f84dd082a11e48aa87590f0e15349d18325070a1aba03bc1631cc239cc1548e6b1c3a39fc73e8597082a23c431986af0d6215341af807710260f9c21e82c7012a01e428d84d9293101e62cb875b0eba1cdc3c5923b226e180a03bd06b22a901ce004800f006e014402e8591000220c4039803100ee18a416780a1011e392c6558e4500f23932047c08f09ba02a41d692f709e6062c76740a999be3b1c76582e10d3a166420a87a323161c443bf80a881430b3c3148cbb1ce639e473e8079889a18cc1a786b080ef01cc01880771c9632ac71a8e4f1c3a39347fb863502c101de0c78031011e01dc1d6832d1d8611ec7694077997639fc73c81891cf9017602880370012000402e80a100ee0e2403c40a18012014402e864e813b129c754408b9ada349c6ac8d37094e3582039cb3916a22ddc5c38b9b175213dc5d6405d800248fc2f4805c80a3003c0288073011630646148c4318b60cb4628408b80e60144007808a81331a7417084dd0dad023e7588cd11d66398499287110efe0b8a045c33d006101ce0048001001e00dc02881770bd2037c032c06518ba182c62d4065867a016e6b68d670c0a35aa028c23b001e00dc0288c5d183230a46258c43069a11e2028c33d001e00dc2e08d6d1a4e356469b8d5117c60ae424f8667069a1e5a01bc0090002000c92a803700a2058c8538ab10dd6159495a405180064d6c76a862d0be100de00480030002003c00b854d006e32ac65d8cd100a2203c6744051801e2f2c668800319762ce49ad861f21be337a01bc0030012000400b85650ac6153400792550da241ac9ad8547039200dc02d82e100ca49c43a9861d00a20d1c2f584fd08420e0c25f87710ef21c3c3a5924b01590196001800f0012000492a86d1002e153402d803726b6019431885e905c241ac2108073011e026404585992926462c3bf84152806393a045ce9d011628ca04cca3501163a82047c4211d660c2475a40739cc239fc73c8e1d0dfe39f2032c003001e002400092550da2005c2a6805b05c200dc835935b0c3e01940288383018e01cc0ff808b186d01ce8358073276e022c71440739d121604759405b87222752028ca311ce6022c74b4037970e26440458b92802f49540e492b51562131c26284b3037620b439486b50caa0b62007c003002e15243e19089006e003c64586a70f621dcc3a28051067a37aa028cbb324b231c2007c0370012000c00b85490f861f048b3908900ea10dc000805102c6016c04780730b2e0b8434c83fb0d4e145c3d887b70f5e07fc10081fb0ee61e1ca4986c90e1e3f6c8e184d9070e428c1d988b7183a31044b784df001e30aa039c69900e61a8419e8098811f016c34c808f0e260272047cd332242353202dc69900b60b840478597067a2c6c1ef8b1e811f0cf4591405b82722d02028c0370006005c8b385490f864224028805b0d321a9c3d887b70f5e1dcc3c1870f05c6023c042859724b24d14a49408f98461c4c73a405b80a21a6402d406b8d9a355a02dc6a7013a) (ReplayFast.packedGroup 6 0x21e41b292da8083002400182e905f60034013803d006a07e4989810f22ba3d9415287070ab207f41e3403d840e000c08982e922723be40aa802d01ee2264903401b801a000c174800905f644e401e8ed5003500f6001800926b6003417482fb19f24c4c89c8027022609ec1038333021a0d9401685f10f3a0e642fb85e5027a1ab459e402b975e2ddc5d48b87096a2e6a013c0030012003417482fb2272006e44d801f215242b2006c00305d2002417d820d001a459c312801b26d5003600487c100060ba400482fb041a33e4015800d004e026a015c00322720ba40048113021a1c54083801f05f6043c1068cf9262600ac04d861f085216b42ba915d05ae22ac065803d001e4dfc7b280ed054a08d49c480e8807b0b5c499803d26fe452c0a38071081e103420590231f6e3d9479a9031205a409c27d843f0af2388201ec049012243fc5aa402b80060ba400482fb004f16f49ad400d8b3a187c32885e901a5002600182e9227200341a9800928ca189c013803d048200ac7f686490c1217aca4284b10aea19f4243827508b900ae001800d0012009c1748353005600f489c90b121da010422182e90be612ec1db889908b901061748440807b000c1748353004e17bc015d4250005009e0068003004e16dc0d340278bde000c004800d05d2190c2ce8ed725ad002600182e906a6003489c8009004e00ac05f862f05ea090483d804b21da09cc019810b08861d4444c845d0bee18242564033806a075c8058fb7009e06a2015c00900060ba40298352804f00242f8400fa7a62c9a004c00305d2002401e80268013003405b8269001a02dc49980510006003405b82e906a642c40f383cb12661c2c12780450c5644e4004810b0e460eec2fa86ab00560d9c256800e80570104002400985ae075c8058fb700120afc070400f84120dec1fe8ed7033e003a006c00305d244e4006805d06a609040158edb220a3fb4304805b0a9500ae025804503f2000c006805d05d200f41a9824103da02fc01a91390bee00cc08584430f7a0e642f286330cae00ac17786090086032c35693168067000c174835300ba012c139827904f6011400680bf007a33b40f6825d11d23f9c21985d30ba2015c0eb803280af1aac3578583006500f6316820d0b3603f429d402f9b8e0d0c581402b871a015c049803d00561054017405780ae3afa030c5ff2475015e7228ecd035a015a02ec00d00060ba41a9802700a7054c025d0b10005009e00182e90bce166c01386931baa4cb4a2983ca804f000c174859b04121a4c01385e901f5009e9ac825520e1003600182e922720034013811102160bd4016804b1db6152c0298ced0be60d4c12084c5037a3f0c19a805b262e163c065814707ba104202dc6290d5a09b2029c62902160444174820d094614ea025c00d004e000c17a81112272042c01685f10f9a0ee42fa402f86862b42013c00305d20d4c01382650795009e00182e906a60034088810b005e44e430e864304a203dc013802c805f000c0068269014e012c85881f912660b5c09d85f507f600bc028c09121fe0662017c9330d421edc3828781057e0d047958239068600ba025ce0112660126410874506822c748e88b1a805736446e884151b71003600182e906a600340158249216208342204043866a010637e86b28067402c8138fb7204640ac7f78f351eca0a4402984711e1500ae00182e921620d4c0f383cb008a3cdc00dc59d0c86112c44b400d800642c4006820d0be1003600190b105d20d4c0f380451e6e0f2c2ce88e88013066433c90fe8007000c0878009000600342b4857a801b000c087800d00124a4c0198003001a002400d802b000201d44858163176e1274021946f026a044c18a87eb227e1f44020835f198e12b486581c5021217142eb8fef1eca3fec775902d1f6e40ac813829503061aea021c003001200cc0158075000200345db894a80831abc358856d0a5e432c4164033800600348b38009121617c2018d0ad232100ae00d8003001a459c01a80408037003402c8008801b000c087800c801f195432980ca801b0024001800d0036014400180090a86003400d832b001e00ac0b186ab026a00c40118013015e4f7411291150d2203149bf827f05f500c600680030012003c01580310cae1062007c00d0036003c01a83a909320d449e783aa80631abc2b684188057003c00180090a86003476d85f08037000c00486232539003e00180090a864a9c006c0090006003c0068569274e0142006c00f0012000c00d800d005600d41d5849906a20d5c2d883ad03fe408c7ec889b009100ae2a1800100861aaa006c01b000600242a1800f238a168c328943b0056010435780310a9a17941e8808b0536016c0068cab19ae129c675400d80b60034019833d094e3062019cea301c61a7c86d400d81d23a3c2be800c8057002400786512876000c00d85a30a8647141f786af0a9a00ac01885e507a200cc19e8119178500ce34c86a10f6e1ebc3dc86c90e9e1db419e8033057a30d4606815f185900ce6138c1f02be302a018c6510d5e058c30d8187116d00ae015805d00c2021c34c82fe80572d045a4821f167d006e007801b028600c200dc00f0036000c0a181dc8037187c32894c70bd242ac11f400f80060024015801b0066003c02886c7018e012c6558cbb19be)) (q (ReplayFast.packedGroup 6 0x4e748c380070cfe51fc670404b8f5215842f1403b8072000401b893f006a012c0178207041a082c0858757010602ec922862f0075014600987d6809700dc000802f006a083401c810b05ce04ac49f85f70096088c00389310baa0144349404b806e0004017810b006a082c106820703f200e449f82e706260c5c1b48397028a4e44029804b015e491416d862f009d014e01b8001005e0b9c189810b00720c5c0a28369006a08342fb812b127e174440285d700a311b40168411095a00ea027d37f01ad012e08587bd0fae0e642f2404985ce4e748a64003817a00b42ba80030d5d00e601c85f0808f187c0234039806e000429c893f0071011ea17840880870b9c9568f891b4614141eb4041a80a4d0201fc5a30ca24dc201ecf21108900de00082e7006e00d402288e903e6175418b403b83be125201bc00105ce00d4022811503e603fc7704035a30e0002019d42f07fa514a017c001243600e2016c021004a13c2013c4c50821007634682e705e64a84113401b8976104200bc0eb00990036002857505aa02f439e4009a29642ec143400581664e02001c3d723ed0006002810f0002000c00282e92272044c0ea82fb0012081c4e487c500a90026001800505d2002417d833902e6043400093992272081434684e903a6003404d91c5033647a42f8400d8006002489c8001000a0ba419c8173029d00260048005000644e40008113048a1f14174801f073204345de40058002000c1749139001a00142738569002e0ce40ad801b0a160e640db401b85d244e49e290b10a260e643f5401780060004002856909ce00341749139048a005c28583990fad005e174869303aa4292002c00305d20d4c00680050002000c1749139048a090400b811102161f5c3e2879f277e22d41cc83930b3e142c21e90b104f209ec355854b08ba130c2f8401780060034120824504920004174913903aa005c50a93b30c52181c06588c50f8a42c4106816d00aa00c200bc00305d207540068001216208342f882970bed0036000800305d244e40068339002e139c0ad82052161005e00182e906a60036001800d032217bc006800100060ba489c82510bfa1f5a006c00305d2002419c90b1008a21c2004c00100060ba489c90b1008a079c3e28f370d2608142ce88d8800b000400182e9227246042b08367000a003408880dd0012073419c856123021ea41248245002e0c2c1cc88f90bba1cca00bc1050a1500360028001000644e417481f3034e42c4103820b0f8a21c408a83011df213aa002c001000644e406887a905d2037400283af0c86149a002c003000246041b3856105d2001419c8009a0e24bac2864005800600048c0836705d244e42b087a9065e1834349800500124c5c19b91b880130004001913901a21ea42fa86510bdd00160e989368003000c17480050b4e0d540049313133e0004131935b04ee1ca2000c00305d200140048355133e4c4c131800305d2001400483552626169c00091390a8e005c3948563053a1092004c003000a00240d992930035002600180050012003417485a704e6107a006c00305d200142d38009048242f48ec81ed03220d5489c801b267e21c401f803b008e009c972856d0a620b1c1be82330a3200740a886a70f621d1411982470326039c97294c90019009e1aa82e900864a9a00dc2e9217a18247e1400d971647445be4009800606cc002c00305d244e4004800505f6056419c81e9008a1fd427782710c7e18448bd82f6800b002401b92930006009c01a800d05d200cc00285eb19da049a002c03700663b6c00d804b004e000c004933f05d244e401e81b7000a0b24168910b0dd2071c294852b005e42640584005806e000c89c803d006618a40068027009607e4004933f0be6001431981c700d24b2c01680a328ed00f601b804b0416009c00688bc8067000c00680270036012c0fc9139006e082c004820709de0ba401e879f02b6042c8858032807b00d401e83c5031e01b491d877906861d2c260402f836a287a016c035071a0184017401b800644e401b804b0416002410384ef05d2156c291853f050614d413d802d084e006a01ecbaf16ee2ea45c38b9326c249aa002d33f22721aac33e81b506ca001429486b4806f17bc013c00d0012000c17480371df2188c0ad805908fe082c013403780120164134800d04dd00ae321867d036a17ca013c00305d244e495180f726361862006c00305d244e4004804b0f9e083c106800d0429006e19992910d0d003600182e9227200242da804a8013000c174913900124c4c17d81f9001a006c013803d006a01048b38629005609cc024932f020640ac7b2804f054a1c1c0fe85588057002401380410c523b6c001916705d20bec006803d040e044c00d8cf903f24c4c89c83390666052c0aa817506ca00b414382b105a21ba40e3802b0f7a0fac2f2402b806a41ac01585f3036a0f7401b906b082612442a6804f012614743ad87370e8e080a027ce451d6210547654037806a00dc835804f00a6024c9db85211956014472540539d2e3ac466f8ec720c6014683087030eb5013e73e8e731cc248ec9e38520809318a44558273009217cc7f686491eaa15d2024c629036a03d4326867c8083002400182e905f6003401382070226006c98991390082043450b8049115612b42fb40498666) (q (ReplayFast.packedGroup 6 0x33f46b792f70ab9001e26c80010036088400b800322ce0b5c08792510b1601049b887e10bd2514c7f483a10466003c9cb8ab6800b006c0008017021e0b9c002810d02261d5c110938a800b007400b800322ce00041ed85490036171408782e705fa0434089879d0f3e11b414790a901f23c241cc9473006a08449c5862b0bd2001c22d846309aa025c09980152136001467e8d75132e08f44e040059dca3ff48008f5f200a0ffc0054003803a000400b810f000600142a18edb0012008405c921f003204cc6d140098002001400d82e7002e000c089810d0f3e13b44e440058006007400d8001002e043c173800502e20034009886729524ecc7f68629071201ec1e98ce7040e0ed40048023015e239c0ed8025255e14242f5804d099e3bc2012c7e90fc6087c3f940238c524ecc21e86071b61004e0028003003a006c0008017021e004c00c835b00864d2200cc0831faa1aa40944013800a006c00b800100060b9c0b889c8801b0b9c089862d041a009a002c003003a006c0008017021e0b9c00691051fda0e241b580050aea221c88a848b090217ac2f3804d231a3bc2006c003003a006c0008017021e0b9c0068013004a02bc05e923f005a339c88a84d30d2617dc2e98410801b000c00e801b0002005c08782e707b600d40fc820d040e0434676801f27163c241cc80070bee186c208800d002a02cc9ed401582660f3c957400d86620d6428b83e280070074000921b002e000c00d810f0a863f5400a82e7273a13b438b40038002486c00e801b002e043c00680af017a3eb47ea86a90032000400b800d0006043c00980af222a007490d8fad017a008c00d84d300560844024802f0bd21abc8bf808d0a063bc2017c01b001a008c009802b04220004024801d015e02f426980030bb2000400b810f002602bc88a921b1f5a006c17385e9062e45fc04685071de100ae006801d00020b9c00b810f24363f54354801300360054013d39d0b36483c2e140038002005c0878013015e445490d801d1f5a02e4041802300360b9c0168003273a453401d400d8036005c00082e7001a05c401480271fda19243ce801f04420102014c10d002d009e000921b00360b9c0068171002e044c3ce801f0f3e088426c8027007e00da013c2e702e20ff42f481f722fe00cc24e401587de0dca006c0012436007400d8017021e009c43391051fda19241b58005001a15d40ed86a9091622cc1788165002a00a40528718804f00041738017003a043c90d801b021a044c3ce879f08da0a3c2788399006a08449c580070bd21334778816e803b000400b810f05ce00741b19365099605540d0401d80020b9c013907d006a082c1038485003a005c9ad80270c4600d40fc801b214e000440b87fb0dd60b9c08785470502458c0108025028e41f401587a904fe1764027402b89e24e2c2ea8692804f007400d90a700021fec40b8017004e00d4a37802b010205943768b5c8057011486782110046032a013d35b230e009c44d946f0c623fb435c855b09e2526a00ec01726b616f401a401b80020b9c00d836326c64874189401b803a005c00d91670be1007600d87c1002d006e00d80350002005c08782e70056219c908810d06260c5c9c5836b2766007401782071db60ed40be92570c0e009401885050ce21aba017c01700020b9c00e80350056219c908831306b6006c01781f90589007600080350056005c089810d003600bc087801d0002005c08780af222a0b9c01a886724220c4c1ad820d1f5a0094104938b276616fc2f68d7d099e3bc4046403799fa0b0c6b793a50ab900be4339211021e0b9c2a38ed524e2044c10884510046017a015c5f1003600d40008017021e0b9c086801d017602f4908865b062e4e2c35785050b721a4a00ec209041a0b9c37b82052716516c8b4801c8037000400b810f05ce00ac89c936300360402015c035002e0004017803710ce459c8e2915f0c3a45d4321854306d61abc01591ff00c500de00b8001006a17c4017c2e702260834104810d008d009e08782e70a8e4d6c311861f28de044c108913f0046053c9c5401b84a217f400f4017800200dc00b913906c64d9485892ed26c64ac40ad81e502221d5c90e4017800200dc49f82e70072005c87d812d00361ae40b8802711020beca3f80070291009e87d85e7280e461a00dc0370002523c00bc00100720b9c01b893f00363fb42f380271db6005c94985250d26164c5448be5088a475200bc00105ce00dc095803910ce006c2f380270222005c17d8edb1fda152c00285750bd60aec89d848106ed005e3148fed220a429c83e805b212233b401280af0bd6019c00b40278072006c32480370bce000401a889b004e529c2f583f105e220ea013c039003600dc2f3803511360004173946f09e24d74028914c8037000401c886705ce00dc095802f1db618a4085811105f60834908820706260c5c1bd8145007a009c00d929319da17cc20888890cf6491a00dc03700020b9c4339211062e05142a5804b003617ca025cdd5072600c2013c00105ce41f467680270be500f68ba8643005647fc078403b80fe08cc01e4039800200dc49f82e7007200ec87d812d02e2012c029888105f651fc0038ce080a700dc01c803b000243ec1108053006a0114108405380020b9c01c8037007643ec49f812d0096) (ReplayFast.packedGroup 3 0x105ce005c087801b003a000c89c936526c605540028113048a1ef4064831b06c63c12002c3631dee026a001c01d0002005c08780030a9200147ea909d2435001600b80030a92459c00d800105ce0f6c002809f021a044c3cf800900220494239800702fe0a7416d8c9306e9002608682e7040e007c3a88f090d85001e04f854900220494239817f053a4b6c24b919b0a663752002c0170006459c00083db0a92006c173800502e200a4089879d003e324c3cf822109b2001c37b9371007e0c4c18b86570cb20dac9dc91850a0e421c04b85f7244e12b40a384110742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31018 : (runProg 6 (evenMask 217) (s31018,get4 s31018 0) p31018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h64 h74 h84 h90 h92 h94 h106 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have u116 := (R (R (R (R (R Z7764 u28 28) u44 44) u52 52) u92 92) u108 108)
  have u124 := (R (R (R (R (R Z3120 u92 92) u108 108) u122 122) u123 123) u128 128)
  have good : Claims4 f s31018 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4062,(R (R Z7669 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z880,Z4856,Z880,Z880⟩,⟨Z1825,Z5250,Z1825,Z1825⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5685 u124 124),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4330 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,Z4963,Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z5436,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z5790,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4515 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5044,Z1358,Z1358⟩,⟨(R Z2213 u44 44),(R Z5519 u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3505,Z6906,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R Z4757 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5152 u84 84) u106 106),Z1659,Z1659⟩,⟨Z2482,(R Z5598 u106 106),Z2482,Z2482⟩,⟨Z3787,(R (R Z7289 u44 44) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4103,(R (R Z7743 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z958,Z4883,Z958,Z958⟩,⟨Z1902,(R Z5271 u106 106),Z1902,Z1902⟩,⟨(R u126 Z2806 126),Z5718,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z294,Z4380,Z294,Z294⟩,⟨(R u71 Z1163 71),(R Z4981 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2046,Z5457,Z2046,Z2046⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z5812 u124 124),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R Z4577 u106 106),Z514,Z514⟩,⟨(R u30 Z1450 30),(R Z5068 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5537,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3642,(R (R Z6955 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),Z4777,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R Z5176 u84 84) u124 124),Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R (R Z5615 u106 106) u124 124),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3833,Z7383,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4156 u84 84),Z7818,(R u65 Z67 65)⟩,⟨Z1051,(R Z4910 u84 84),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z5289,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2852,Z5739,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z328 71),Z4428,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1201,(R Z5000 u124 124),Z1201,Z1201⟩,⟨Z2071,Z5475,Z2071,Z2071⟩,⟨Z3323,(R Z5845 u124 124),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4655,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5105 u84 84) u106 106),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2382 126),Z5555,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3691,Z7182,Z3691,Z3691⟩⟩,⟨⟨Z795,Z4813,Z795,Z795⟩,⟨Z1754,Z5215,Z1754,Z1754⟩,⟨Z2605,Z5638,Z2605,Z2605⟩,⟨Z3875,(R (R Z7470 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,(R Z4214 u106 106),Z161,Z161⟩,⟨(R u30 Z1078 30),Z4929,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1974,Z5419,Z1974,Z1974⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5766 u106 106) u124 124),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4458,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5019 u106 106) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5499,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,(R (R Z6808 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z649,(R Z4716 u124 124),Z649,Z649⟩,⟨Z1591,(R (R Z5125 u84 84) u124 124),Z1591,Z1591⟩,⟨(R u127 Z2433 127),(R Z5575 u124 124),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3741,Z7243,Z3741,Z3741⟩⟩,⟨⟨(R u1 Z817 1),Z4832,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z5232,Z1794,Z1794⟩,⟨Z2655,Z5659,Z2655,Z2655⟩,⟨Z4006,(R (R Z7557 u44 44) u108 108),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4074,(R (R Z7692 u28 28) u92 92),(R u1 Z14 1)⟩,⟨(R u90 Z899 90),(R Z4864 u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u116 Z1847 116),(R Z5256 u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2755,Z5694,Z2755,Z2755⟩⟩,⟨⟨Z267,Z4346,Z267,Z267⟩,⟨(R Z1127 u94 94),Z4968,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5441 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z5794 u124 124),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4532,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5049 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2233,Z5524,Z2233,Z2233⟩,⟨Z3521,Z6911,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z4761 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5157 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5602,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3805,(R (R Z7310 u28 28) u92 92),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4116 u124 124),(R (R Z7754 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z4887 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1909,(R (R Z5275 u106 106) u124 124),Z1909,Z1909⟩,⟨(R u126 Z2813 126),(R Z5723 u124 124),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4392,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z4986,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z5461,Z2053,Z2053⟩,⟨(R u126 Z3207 126),(R Z5821 u124 124),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z523,(R (R Z4582 u106 106) u124 124),Z523,Z523⟩,⟨(R Z1473 u61 61),(R Z5088 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2325,(R Z5542 u106 106),Z2325,Z2325⟩,⟨Z3649,(R (R Z6978 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z770,(R Z4782 u124 124),Z770,Z770⟩,⟨Z1724,(R (R Z5181 u84 84) u124 124),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z5620,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3840,(R (R Z7394 u44 44) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4176 u84 84),(R (R Z7823 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1058,(R Z4915 u84 84),Z1058,Z1058⟩,⟨Z1952,Z5294,Z1952,Z1952⟩,⟨(R u127 Z2856 127),Z5744,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4432 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,Z5006,Z1212,Z1212⟩,⟨Z2075,(R Z5479 u124 124),Z2075,Z2075⟩,⟨Z3335,Z5857,Z3335,Z3335⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4668 u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1554,(R Z5109 u84 84),Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z5560,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3712,(R (R Z7192 u28 28) u92 92),Z3712,Z3712⟩⟩,⟨⟨Z800,Z4817,Z800,Z800⟩,⟨Z1761,Z5219,Z1761,Z1761⟩,⟨Z2632,Z5643,Z2632,Z2632⟩,⟨Z3918,(R (R Z7491 u28 28) u92 92),Z3918,Z3918⟩⟩⟩,⟨⟨⟨Z185,Z4224,Z185,Z185⟩,⟨(R u30 Z1084 30),Z4933,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1981 7),Z5423,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2905 116),(R Z5771 u106 106),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4470,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5025,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2123 121),(R Z5504 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3424,(R (R Z6835 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z654,Z4736,Z654,Z654⟩,⟨(R u127 Z1597 127),(R (R Z5138 u84 84) u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2439 127),Z5581,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3759,Z7265,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),Z4838,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z5237 u106 106),Z1802,Z1802⟩,⟨(R u116 Z2695 116),(R Z5665 u106 106),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R Z4012 u106 106),(R (R Z7589 u28 28) u92 92),(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4081 u106 106),(R (R Z7714 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),Z4870,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1866 u108 108),Z5261,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2764,(R Z5708 u106 106),Z2764,Z2764⟩⟩,⟨⟨Z271,Z4354,Z271,Z271⟩,⟨(R u7 Z1135 7),Z4972,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,Z5446,Z2024,Z2024⟩,⟨(R u121 Z2963 121),Z5802,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z4562 u106 106),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨Z1381,(R Z5058 u84 84),Z1381,Z1381⟩,⟨(R (R Z2240 u108 108) u123 123),Z5528,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3574,Z6926,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4766 u84 84) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5162 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z5606 u124 124),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3823,Z7348,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4136 u84 84),(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),(R u1 Z38 1)⟩,⟨Z976,(R Z4892 u124 124),Z976,Z976⟩,⟨Z1921,Z5280,Z1921,Z1921⟩,⟨Z2821,Z5728,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z319 71),Z4404,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z4991,Z1182,Z1182⟩,⟨Z2059,(R Z5466 u106 106),Z2059,Z2059⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z5826 u124 124),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z540,Z4612,Z540,Z540⟩,⟨Z1490,(R Z5093 u84 84),Z1490,Z1490⟩,⟨Z2336,(R Z5546 u106 106),Z2336,Z2336⟩,⟨Z3663,(R (R Z6995 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z777,(R Z4803 u106 106),Z777,Z777⟩,⟨Z1732,(R (R Z5190 u84 84) u124 124),Z1732,Z1732⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5625,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3859,Z7438,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4200,(R (R Z7833 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R (R Z4919 u84 84) u124 124),Z1067,Z1067⟩,⟨Z1961,(R Z5301 u124 124),Z1961,Z1961⟩,⟨(R u127 Z2862 127),(R Z5754 u106 106),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4442,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,(R Z5010 u124 124),Z1224,Z1224⟩,⟨Z2079,(R Z5486 u124 124),Z2079,Z2079⟩,⟨Z3352,(R Z5866 u124 124),Z3352,Z3352⟩⟩,⟨⟨Z628,Z4680,Z628,Z628⟩,⟨Z1581,(R (R Z5113 u84 84) u124 124),Z1581,Z1581⟩,⟨Z2403,(R Z5564 u124 124),Z2403,Z2403⟩,⟨Z3719,Z7201,Z3719,Z3719⟩⟩,⟨⟨Z804,Z4822,Z804,Z804⟩,⟨Z1765,Z5224,Z1765,Z1765⟩,⟨(R u116 Z2640 116),(R Z5648 u124 124),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨(R Z3978 u84 84),(R (R Z7508 u44 44) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4242,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1093 30),Z4953,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1990 7),Z5427,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2911 116),(R Z5776 u106 106),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4478,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),Z5031,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u106 106),(R Z5511 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3434,(R (R Z6865 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z683 74),Z4745,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u30 Z1620 30),(R Z5142 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u127 Z2444 127),(R Z5588 u106 106),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3775,Z7272,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),Z4844,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,Z5241,Z1813,Z1813⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),(R Z5669 u106 106),(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩,⟨Z4026,(R (R Z7608 u44 44) u108 108),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R (R Z7727 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z926,Z4878,Z926,Z926⟩,⟨Z1894,(R Z5266 u124 124),Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R Z5713 u106 106),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z289,Z4360,Z289,Z289⟩,⟨(R u7 Z1146 7),Z4976,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,(R Z5452 u124 124),Z2036,Z2036⟩,⟨(R u57 Z3022 57),Z5807,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,(R Z4568 u106 106),Z496,Z496⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5062 u84 84),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2310,Z5533,Z2310,Z2310⟩,⟨Z3613,Z6940,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),Z4772,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5168 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z5611 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3828,Z7372,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4148 u84 84),(R (R Z7804 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4904 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1925,Z5285,Z1925,Z1925⟩,⟨Z2829,Z5733,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z324 71),(R Z4414 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1195,Z4995,Z1195,Z1195⟩,⟨Z2067,(R Z5470 u106 106),Z2067,Z2067⟩,⟨Z3317,Z5838,Z3317,Z3317⟩⟩,⟨⟨Z545,(R Z4642 u124 124),Z545,Z545⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5100 u84 84) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z5551,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3675,Z7017,Z3675,Z3675⟩⟩,⟨⟨Z788,Z4808,Z788,Z788⟩,⟨Z1741,Z5211,Z1741,Z1741⟩,⟨(R u116 Z2590 116),(R Z5630 u124 124),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3863,Z7462,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4204,(R (R Z7843 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,Z4925,Z1074,Z1074⟩,⟨Z1968,Z5307,Z1968,Z1968⟩,⟨(R u127 Z2869 127),(R (R Z5759 u106 106) u124 124),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4451,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1231 u84 84),(R Z5015 u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2083,Z5494,Z2083,Z2083⟩,⟨Z3373,(R (R Z6783 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z635,Z4695,Z635,Z635⟩,⟨Z1585,(R Z5119 u84 84),Z1585,Z1585⟩,⟨Z2428,(R Z5570 u124 124),Z2428,Z2428⟩,⟨Z3735,(R (R Z7217 u28 28) u92 92),Z3735,Z3735⟩⟩,⟨⟨Z808,Z4827,Z808,Z808⟩,⟨Z1788,Z5228,Z1788,Z1788⟩,⟨(R u116 Z2646 116),Z5655,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3997,(R (R (R (R Z7527 u28 28) u44 44) u92 92) u108 108),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4316,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,Z4957,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5432,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2920,(R (R Z5781 u106 106) u124 124),Z2920,Z2920⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4495,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5039,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2189,Z5515,Z2189,Z2189⟩,⟨Z3445,Z6901,Z3445,Z3445⟩⟩,⟨⟨(R u74 Z691 74),(R Z4753 u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5148 u84 84) u106 106),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2463,Z5593,Z2463,Z2463⟩,⟨Z3782,(R (R Z7279 u44 44) u108 108),Z3782,Z3782⟩⟩,⟨⟨Z864,Z4852,Z864,Z864⟩,⟨Z1817,(R Z5245 u124 124),Z1817,Z1817⟩,⟨Z2719,Z5675,Z2719,Z2719⟩,⟨Z4038,(R (R Z7639 u44 44) u108 108),Z4038,Z4038⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4064,(R (R Z7678 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z883,(R Z4857 u124 124),Z883,Z883⟩,⟨Z1831,Z5251,Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),Z5689,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4334,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4964 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),Z5437,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z5791,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4524,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),(R Z5045 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2226,Z5521,Z2226,Z2226⟩,⟨Z3510,(R (R Z6907 u28 28) u92 92),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4758 u84 84) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5153 u84 84) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z5599,Z2484,Z2484⟩,⟨Z3789,Z7300,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4107,(R (R (R (R Z7744 u28 28) u44 44) u92 92) u108 108),(R u65 Z29 65)⟩,⟨Z961,Z4884,Z961,Z961⟩,⟨Z1903,(R Z5272 u106 106),Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z5719,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z295,(R Z4381 u106 106),Z295,Z295⟩,⟨(R u71 Z1165 71),Z4982,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z5458,Z2047,Z2047⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5814 u124 124),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R Z4578 u106 106),Z515,Z515⟩,⟨(R u30 Z1453 30),(R Z5069 u84 84),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2321 u61 61),Z5538,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3644,(R (R Z6961 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z751 71),Z4779,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1718,(R Z5178 u84 84),Z1718,Z1718⟩,⟨(R u121 Z2544 121),Z5617,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3835,(R (R Z7384 u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4158 u84 84),(R (R Z7819 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1053,(R (R Z4911 u84 84) u106 106),Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5290 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2853 127),Z5740,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4429 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1202,(R Z5002 u106 106),Z1202,Z1202⟩,⟨Z2072,Z5476,Z2072,Z2072⟩,⟨Z3326,(R Z5848 u124 124),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z573 74),Z4658,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5106 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2384 126),Z5556,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3707,Z7183,Z3707,Z3707⟩⟩,⟨⟨Z797,Z4814,Z797,Z797⟩,⟨Z1757,Z5216,Z1757,Z1757⟩,⟨(R Z2611 u122 122),Z5639,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3881,Z7474,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z162,(R Z4216 u106 106),Z162,Z162⟩,⟨Z1079,Z4930,Z1079,Z1079⟩,⟨Z1975,Z5420,Z1975,Z1975⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5768 u106 106),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4460,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),Z5021,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2100 57),Z5500,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3386,(R (R Z6814 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z650,(R Z4722 u124 124),Z650,Z650⟩,⟨(R u127 Z1592 127),(R Z5127 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2435 127),Z5577,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3752,(R (R Z7244 u44 44) u108 108),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),Z4834,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,(R Z5233 u124 124),Z1796,Z1796⟩,⟨Z2658,(R Z5661 u124 124),Z2658,Z2658⟩,⟨Z4008,(R (R Z7568 u28 28) u92 92),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R (R (R (R Z7693 u28 28) u44 44) u92 92) u108 108),(R u1 Z16 1)⟩,⟨(R u90 Z907 90),(R Z4865 u106 106),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u116 Z1854 116),(R Z5258 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2757,(R Z5696 u124 124),Z2757,Z2757⟩⟩,⟨⟨Z268,Z4348,Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z4969 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),Z5443,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5796,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4535,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨(R Z1366 u28 28),Z5051,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2236 u108 108) u123 123),Z5525,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3524,Z6912,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z4762 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R Z5158 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5603,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3806,Z7336,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u84 84),(R (R (R (R Z7755 u28 28) u44 44) u92 92) u108 108),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z4889,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,Z5277,Z1914,Z1914⟩,⟨(R u126 Z2815 126),Z5725,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4394,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z4987,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,(R Z5462 u124 124),Z2055,Z2055⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5823,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z525,(R (R Z4584 u106 106) u124 124),Z525,Z525⟩,⟨Z1484,(R Z5089 u84 84),Z1484,Z1484⟩,⟨Z2330,(R Z5543 u106 106),Z2330,Z2330⟩,⟨Z3651,(R (R Z6982 u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨Z771,Z4800,Z771,Z771⟩,⟨Z1726,(R Z5183 u84 84),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z5621,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3841,(R (R Z7413 u28 28) u92 92),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4182 u84 84) u124 124),Z7824,Z88⟩,⟨Z1060,(R Z4916 u84 84),Z1060,Z1060⟩,⟨Z1953,(R Z5296 u124 124),Z1953,Z1953⟩,⟨Z2857,(R Z5745 u124 124),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z333 71),Z4434,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,Z5007,Z1217,Z1217⟩,⟨Z2076,Z5482,Z2076,Z2076⟩,⟨Z3337,(R Z5858 u124 124),Z3337,Z3337⟩⟩,⟨⟨Z599,Z4675,Z599,Z599⟩,⟨Z1559,(R Z5110 u84 84),Z1559,Z1559⟩,⟨(R Z2396 u106 106),Z5561,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3713,Z7197,Z3713,Z3713⟩⟩,⟨⟨Z801,Z4818,Z801,Z801⟩,⟨(R Z1762 u106 106),(R Z5220 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2634 u52 52),Z5644,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3947,Z7495,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4226,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1087 30),Z4934,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1984 7),Z5424,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2907,(R (R Z5772 u106 106) u124 124),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z366 71),Z4472,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5026,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2125 121),(R Z5506 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u30 Z655 30),Z4739,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u127 Z1598 127),(R Z5139 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2440,(R Z5582 u124 124),Z2440,Z2440⟩,⟨Z3760,Z7266,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),(R Z4839 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,Z5238,Z1803,Z1803⟩,⟨(R u116 Z2698 116),(R Z5666 u106 106),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z4014,(R (R Z7591 u28 28) u92 92),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4082 u106 106),Z7718,(R u65 Z20 65)⟩,⟨Z917,(R Z4874 u124 124),Z917,Z917⟩,⟨Z1871,Z5263,Z1871,Z1871⟩,⟨(R Z2766 u125 125),(R Z5709 u106 106),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z285,Z4355,Z285,Z285⟩,⟨(R u7 Z1139 7),Z4973,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5448,Z2030,Z2030⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z5803,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4563 u106 106),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5059 u84 84),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2241 u123 123),Z5529,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3579,Z6927,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z736 71),Z4769,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R Z5163 u84 84) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z5608 u106 106),Z2507,Z2507⟩,⟨Z3824,(R (R Z7349 u44 44) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4138 u84 84),(R (R (R (R Z7765 u28 28) u44 44) u92 92) u108 108),(R u1 Z39 1)⟩,⟨Z982,(R Z4896 u124 124),Z982,Z982⟩,⟨Z1922,Z5281,Z1922,Z1922⟩,⟨Z2825,Z5729,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4408,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1187,(R Z4992 u106 106),Z1187,Z1187⟩,⟨Z2061,(R Z5467 u106 106),Z2061,Z2061⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z5830 u124 124),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z541,(R Z4614 u124 124),Z541,Z541⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5094 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2339,(R Z5547 u106 106),Z2339,Z2339⟩,⟨Z3665,(R (R Z6996 u28 28) u92 92),Z3665,Z3665⟩⟩,⟨⟨Z779,Z4804,Z779,Z779⟩,⟨Z1734,Z5208,Z1734,Z1734⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5626,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3860,(R (R Z7440 u44 44) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4201,Z7834,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z4922,Z1070,Z1070⟩,⟨Z1962,Z5303,Z1962,Z1962⟩,⟨(R u127 Z2865 127),(R Z5755 u106 106),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4446,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,(R Z5012 u106 106),Z1228,Z1228⟩,⟨Z2080,Z5488,Z2080,Z2080⟩,⟨Z3353,(R Z5869 u124 124),Z3353,Z3353⟩⟩,⟨⟨Z629,Z4684,Z629,Z629⟩,⟨Z1582,(R Z5116 u84 84),Z1582,Z1582⟩,⟨Z2405,Z5566,Z2405,Z2405⟩,⟨Z3721,Z7203,Z3721,Z3721⟩⟩,⟨⟨Z805,Z4823,Z805,Z805⟩,⟨Z1773,(R Z5225 u106 106),Z1773,Z1773⟩,⟨(R u116 Z2642 116),(R Z5650 u124 124),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z3980 u84 84),(R (R Z7512 u28 28) u92 92),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4244,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1103,Z4954,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5428,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,(R (R Z5777 u106 106) u124 124),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z370 71),Z4482,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),Z5032,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5512,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3437,(R (R Z6874 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u74 Z685 74),Z4747,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5143 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2446 127),Z5589,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3776,Z7273,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),Z4846,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5242,Z1814,Z1814⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R Z5670 u106 106) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩,⟨Z4028,(R (R Z7614 u44 44) u108 108),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R (R Z7729 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z932,Z4879,Z932,Z932⟩,⟨Z1898,(R Z5268 u106 106),Z1898,Z1898⟩,⟨(R Z2771 u125 125),(R Z5714 u106 106),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z291,(R Z4362 u124 124),Z291,Z291⟩,⟨(R u7 Z1148 7),(R Z4977 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R Z5454 u106 106),Z2041,Z2041⟩,⟨(R u57 Z3032 57),Z5808,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z499,(R Z4571 u106 106),Z499,Z499⟩,⟨(R Z1393 u123 123),(R (R Z5063 u84 84) u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5534,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3619,Z6941,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),Z4773,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5170 u84 84) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R Z5612 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3829,Z7377,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4150 u84 84) u106 106),(R (R Z7808 u44 44) u108 108),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1023,(R Z4906 u84 84),Z1023,Z1023⟩,⟨Z1928,Z5286,Z1928,Z1928⟩,⟨Z2837,Z5734,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z4996,Z1197,Z1197⟩,⟨Z2068,(R (R Z5471 u106 106) u124 124),Z2068,Z2068⟩,⟨Z3318,Z5839,Z3318,Z3318⟩⟩,⟨⟨Z546,Z4650,Z546,Z546⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5102 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2346 u125 125),Z5552,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3677,Z7024,Z3677,Z3677⟩⟩,⟨⟨Z790,Z4809,Z790,Z790⟩,⟨Z1744,(R Z5212 u106 106),Z1744,Z1744⟩,⟨(R u116 Z2598 116),Z5632,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3864,Z7463,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4206,(R (R Z7845 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,Z4926,Z1075,Z1075⟩,⟨Z1971,(R Z5308 u124 124),Z1971,Z1971⟩,⟨Z2874,(R Z5761 u106 106),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z342 7),Z4454,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1233 u84 84),(R Z5016 u106 106),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2086 57),Z5495,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z6794,Z3375,Z3375⟩⟩,⟨⟨Z644,Z4699,Z644,Z644⟩,⟨(R u127 Z1586 127),(R Z5121 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2430 127),Z5572,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3737,Z7227,Z3737,Z3737⟩⟩,⟨⟨Z809,(R Z4828 u106 106),Z809,Z809⟩,⟨Z1790,Z5229,Z1790,Z1790⟩,⟨(R u116 Z2649 116),Z5656,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3999,(R (R Z7530 u28 28) u92 92),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4318,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,Z4958,Z1109,Z1109⟩,⟨(R u7 Z1997 7),(R Z5433 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2923 116),(R Z5783 u106 106),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4506 u124 124),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z5040 u124 124),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2207,Z5516,Z2207,Z2207⟩,⟨Z3469,Z6902,Z3469,Z3469⟩⟩,⟨⟨Z693,(R Z4754 u84 84),Z693,Z693⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5149 u84 84) u106 106),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5594,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3783,(R (R Z7283 u44 44) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z868,Z4853,Z868,Z868⟩,⟨Z1818,Z5247,Z1818,Z1818⟩,⟨Z2735,(R Z5678 u124 124),Z2735,Z2735⟩,⟨(R Z4042 u124 124),(R (R (R (R Z7648 u28 28) u44 44) u92 92) u108 108),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4068,(R (R Z7682 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z887,(R Z4861 u106 106),Z887,Z887⟩,⟨(R (R Z1843 u44 44) u52 52),Z5252,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2748,(R Z5691 u124 124),Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4338,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),Z4966,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),Z5439,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z5792,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4526,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z5047,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2228,(R Z5522 u106 106),Z2228,Z2228⟩,⟨Z3512,Z6909,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R Z4759 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R (R Z5154 u84 84) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z5600,Z2489,Z2489⟩,⟨Z3801,Z7304,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4112,(R (R Z7749 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4885,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,(R Z5273 u106 106),Z1905,Z1905⟩,⟨(R u126 Z2809 126),Z5720,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z296,(R Z4384 u106 106),Z296,Z296⟩,⟨(R u71 Z1167 71),Z4983,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z5459,Z2048,Z2048⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5817,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z518,(R Z4579 u106 106),Z518,Z518⟩,⟨(R u30 Z1455 30),(R Z5070 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2322,Z5539,Z2322,Z2322⟩,⟨Z3645,Z6965,Z3645,Z3645⟩⟩,⟨⟨Z758,Z4780,Z758,Z758⟩,⟨Z1720,(R Z5179 u84 84),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z5618,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3837,(R (R Z7388 u44 44) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4162 u84 84),Z7820,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1054,(R Z4912 u84 84),Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),Z5292,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2854,(R Z5741 u124 124),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z330 71),(R Z4430 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1207,Z5003,Z1207,Z1207⟩,⟨Z2073,Z5477,Z2073,Z2073⟩,⟨Z3327,(R Z5850 u124 124),Z3327,Z3327⟩⟩,⟨⟨(R u74 Z574 74),Z4662,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5107 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2388 126),(R Z5557 u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3708,(R (R Z7184 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z798,Z4815,Z798,Z798⟩,⟨(R Z1759 u106 106),Z5217,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2613,Z5640,Z2613,Z2613⟩,⟨Z3895,(R (R Z7479 u44 44) u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z163,Z4218,Z163,Z163⟩,⟨(R u30 Z1081 30),Z4931,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1976,(R Z5421 u106 106),Z1976,Z1976⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5769 u106 106),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4462 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),Z5023,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2102 57),(R Z5501 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3388,(R (R Z6825 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z651,(R Z4724 u124 124),Z651,Z651⟩,⟨(R u127 Z1594 127),(R (R Z5128 u84 84) u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2437 127),Z5578,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3756,(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),Z4835,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5235,Z1797,Z1797⟩,⟨(R Z2665 u123 123),(R Z5663 u106 106),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨(R Z4010 u106 106),(R (R Z7578 u28 28) u92 92),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4079,(R (R Z7708 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u90 Z908 90),(R (R Z4866 u106 106) u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u116 Z1860 116),Z5259,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2758,(R Z5703 u124 124),Z2758,Z2758⟩⟩,⟨⟨Z269,Z4351,Z269,Z269⟩,⟨Z1129,Z4970,Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z5444 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z5798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4546 u124 124),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1378,(R Z5052 u124 124),Z1378,Z1378⟩,⟨(R (R Z2238 u108 108) u123 123),Z5526,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3545,(R (R Z6913 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z4763 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5159 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u128 128),Z5604,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3808,Z7337,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u84 84),(R (R (R (R Z7759 u28 28) u44 44) u92 92) u108 108),(R u65 Z34 65)⟩,⟨Z971,Z4890,Z971,Z971⟩,⟨Z1919,Z5278,Z1919,Z1919⟩,⟨(R u126 Z2816 126),Z5726,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4400,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z4988,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,(R Z5464 u106 106),Z2057,Z2057⟩,⟨(R u127 Z3257 127),Z5824,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z529,Z4603,Z529,Z529⟩,⟨Z1485,(R Z5091 u84 84),Z1485,Z1485⟩,⟨Z2332,(R Z5544 u106 106),Z2332,Z2332⟩,⟨Z3653,(R (R Z6988 u44 44) u108 108),Z3653,Z3653⟩⟩,⟨⟨Z774,Z4801,Z774,Z774⟩,⟨Z1729,(R (R Z5185 u84 84) u124 124),Z1729,Z1729⟩,⟨Z2556,Z5622,Z2556,Z2556⟩,⟨Z3854,(R (R Z7434 u28 28) u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4196,(R (R Z7827 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1062,(R Z4917 u84 84),Z1062,Z1062⟩,⟨Z1955,Z5298,Z1955,Z1955⟩,⟨(R u127 Z2859 127),(R Z5748 u124 124),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z334,Z4438,Z334,Z334⟩,⟨Z1222,Z5008,Z1222,Z1222⟩,⟨Z2077,Z5484,Z2077,Z2077⟩,⟨Z3339,(R Z5860 u124 124),Z3339,Z3339⟩⟩,⟨⟨Z609,Z4677,Z609,Z609⟩,⟨Z1564,(R Z5111 u84 84),Z1564,Z1564⟩,⟨Z2401,Z5562,Z2401,Z2401⟩,⟨Z3715,(R (R Z7198 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z802,Z4819,Z802,Z802⟩,⟨(R Z1763 u106 106),Z5222,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2635 u52 52),(R Z5645 u124 124),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3955,(R (R Z7497 u44 44) u108 108),Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z189,Z4233,Z189,Z189⟩,⟨Z1088,(R Z4935 u124 124),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5425,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2908,(R Z5774 u106 106),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z367 71),(R Z4474 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5027 u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2126 121),Z5509,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R (R Z6852 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u74 Z679 74),Z4742,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1600,(R Z5140 u84 84),Z1600,Z1600⟩,⟨(R u127 Z2441 127),(R Z5584 u124 124),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3762,Z7267,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),Z4840,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5239,Z1805,Z1805⟩,⟨(R u116 Z2704 116),(R Z5667 u106 106),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z4018,(R (R Z7592 u28 28) u92 92),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u106 106),(R (R Z7719 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z919,Z4876,Z919,Z919⟩,⟨Z1879,Z5264,Z1879,Z1879⟩,⟨(R Z2767 u125 125),(R Z5710 u106 106),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z287,Z4356,Z287,Z287⟩,⟨(R u7 Z1141 7),Z4974,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2033,Z5450,Z2033,Z2033⟩,⟨(R u57 Z3020 57),Z5804,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u106 106),(R Z4564 u106 106),(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5060 u84 84),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2295,(R Z5530 u124 124),Z2295,Z2295⟩,⟨Z3595,Z6929,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z739 71),Z4770,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5165 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z5609 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3825,(R (R (R (R Z7358 u28 28) u44 44) u92 92) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4140 u84 84),Z7798,(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4899 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1923,Z5282,Z1923,Z1923⟩,⟨Z2826,(R Z5730 u124 124),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),Z4410,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1189,Z4993,Z1189,Z1189⟩,⟨Z2062,(R Z5468 u106 106),Z2062,Z2062⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5833 u124 124),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z543,(R Z4616 u124 124),Z543,Z543⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5096 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5548 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3670,(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z785,Z4806,Z785,Z785⟩,⟨Z1735,Z5209,Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),Z5628,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3861,(R (R Z7446 u28 28) u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4202,(R (R Z7837 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,Z4923,Z1072,Z1072⟩,⟨Z1965,Z5304,Z1965,Z1965⟩,⟨(R u127 Z2866 127),(R Z5757 u106 106),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4448,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R Z5013 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2081,Z5490,Z2081,Z2081⟩,⟨Z3357,(R (R Z6727 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z631,(R Z4686 u124 124),Z631,Z631⟩,⟨(R u127 Z1583 127),(R (R Z5117 u84 84) u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2408,Z5567,Z2408,Z2408⟩,⟨Z3722,Z7204,Z3722,Z3722⟩⟩,⟨⟨Z806,(R Z4824 u124 124),Z806,Z806⟩,⟨Z1782,Z5226,Z1782,Z1782⟩,⟨(R u116 Z2643 116),(R Z5653 u106 106),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3990,(R (R Z7518 u44 44) u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z194,(R Z4246 u124 124),Z194,Z194⟩,⟨Z1105,Z4955,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5429 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2916 116),(R Z5779 u106 106),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z386,Z4486,Z386,Z386⟩,⟨(R u121 Z1279 121),(R Z5034 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),Z5513,(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3439,(R (R Z6878 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z687,Z4748,Z687,Z687⟩,⟨Z1640,(R Z5144 u84 84),Z1640,Z1640⟩,⟨Z2449,Z5590,Z2449,Z2449⟩,⟨Z3778,(R (R Z7274 u44 44) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),(R Z4847 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,Z5243,Z1815,Z1815⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u124 124),Z5673,(R (R u116 (R Z2717 u84 84) 116) u124 124),(R (R u116 (R Z2717 u84 84) 116) u124 124)⟩,⟨Z4030,(R (R Z7623 u44 44) u108 108),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R (R (R (R Z7737 u28 28) u44 44) u92 92) u108 108),(R u65 Z26 65)⟩,⟨Z938,Z4880,Z938,Z938⟩,⟨Z1899,(R Z5269 u106 106),Z1899,Z1899⟩,⟨(R u126 Z2800 126),(R (R Z5715 u106 106) u124 124),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z292,(R Z4364 u124 124),Z292,Z292⟩,⟨(R u71 Z1158 71),Z4979,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z5455,Z2042,Z2042⟩,⟨(R u57 Z3033 57),(R Z5809 u124 124),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z500,(R Z4575 u106 106),Z500,Z500⟩,⟨Z1447,(R Z5064 u84 84),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),Z5535,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,(R (R Z6942 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R Z4774 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5172 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),(R Z5613 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3830,(R (R Z7379 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4152 u84 84) u106 106),(R (R Z7812 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1032,(R Z4907 u84 84),Z1032,Z1032⟩,⟨Z1931,Z5287,Z1931,Z1931⟩,⟨(R Z2850 u63 63),(R Z5736 u124 124),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4422,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1199,Z4997,Z1199,Z1199⟩,⟨Z2069,Z5473,Z2069,Z2069⟩,⟨Z3319,Z5840,Z3319,Z3319⟩⟩,⟨⟨Z551,Z4652,Z551,Z551⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5103 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2347 u125 125),Z5553,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3689,(R (R Z7027 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z791,Z4810,Z791,Z791⟩,⟨Z1750,Z5213,Z1750,Z1750⟩,⟨(R u116 Z2599 116),Z5634,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3866,(R (R Z7464 u44 44) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,Z4208,(R (R Z7850 u44 44) u108 108),Z141⟩,⟨Z1076,(R Z4927 u106 106),Z1076,Z1076⟩,⟨Z1972,(R Z5310 u124 124),Z1972,Z1972⟩,⟨Z2878,(R Z5762 u106 106),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z343 7),Z4455,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1234 u84 84),(R Z5017 u106 106),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u57 Z2089 57),Z5496,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,(R (R Z6796 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z646,(R Z4702 u124 124),Z646,Z646⟩,⟨(R u127 Z1588 127),(R Z5122 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2431,Z5573,Z2431,Z2431⟩,⟨Z3738,(R (R Z7228 u28 28) u92 92),Z3738,Z3738⟩⟩,⟨⟨Z810,Z4829,Z810,Z810⟩,⟨Z1792,Z5230,Z1792,Z1792⟩,⟨Z2651,Z5657,Z2651,Z2651⟩,⟨Z4002,(R (R Z7542 u44 44) u108 108),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4322,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5434,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2928 u128 128),(R (R Z5784 u106 106) u124 124),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4513 u106 106),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1341,Z5042,Z1341,Z1341⟩,⟨(R Z2210 u44 44),Z5517,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3495,Z6903,Z3495,Z3495⟩⟩,⟨⟨(R u74 Z696 74),(R Z4755 u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5150 u84 84) u106 106),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5595,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3784,Z7286,Z3784,Z3784⟩⟩,⟨⟨Z871,Z4854,Z871,Z871⟩,⟨Z1819,(R Z5248 u106 106),Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z5680,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4044 u124 124),(R (R Z7663 u44 44) u108 108),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4072,(R (R Z7690 u28 28) u92 92),(R u1 Z12 1)⟩,⟨(R u90 Z895 90),(R Z4862 u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5254,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2749,Z5693,Z2749,Z2749⟩⟩,⟨⟨Z247,Z4342,Z247,Z247⟩,⟨(R Z1126 u94 94),Z4967,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),Z5440,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z5793,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4530,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5048,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2230,Z5523,Z2230,Z2230⟩,⟨Z3515,Z6910,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z716 7),(R Z4760 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2495,Z5601,Z2495,Z2495⟩,⟨Z3803,Z7306,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4114 u124 124),(R (R (R (R Z7750 u28 28) u44 44) u92 92) u108 108),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4886,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1908,(R Z5274 u106 106),Z1908,Z1908⟩,⟨(R u126 Z2812 126),Z5722,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z298,Z4386,Z298,Z298⟩,⟨(R u71 Z1169 71),Z4985,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z5460,Z2052,Z2052⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z5820,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4580 u106 106),Z519,Z519⟩,⟨Z1464,(R (R Z5071 u84 84) u124 124),Z1464,Z1464⟩,⟨Z2323,(R Z5540 u124 124),Z2323,Z2323⟩,⟨Z3647,Z6976,Z3647,Z3647⟩⟩,⟨⟨Z764,Z4781,Z764,Z764⟩,⟨Z1723,(R Z5180 u84 84),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z5619,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3839,(R (R Z7392 u44 44) u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4168 u84 84),Z7822,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1056,(R Z4913 u84 84),Z1056,Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),Z5293,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2855,Z5743,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z331 71),(R Z4431 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z5004,Z1210,Z1210⟩,⟨Z2074,Z5478,Z2074,Z2074⟩,⟨Z3328,(R Z5855 u124 124),Z3328,Z3328⟩⟩,⟨⟨(R u74 Z583 74),(R Z4666 u124 124),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1553,(R Z5108 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z5559,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3710,Z7187,Z3710,Z3710⟩⟩,⟨⟨Z799,(R Z4816 u106 106),Z799,Z799⟩,⟨(R Z1760 u106 106),Z5218,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2625,(R Z5641 u124 124),Z2625,Z2625⟩,⟨(R Z3903 u84 84),Z7480,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4222,Z164,Z164⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨Z1977,Z5422,Z1977,Z1977⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5770 u106 106),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4464 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5024,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2121 121),Z5503,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3390,(R (R Z6829 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z652,Z4734,Z652,Z652⟩,⟨(R u127 Z1595 127),(R Z5132 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2438,(R Z5579 u124 124),Z2438,Z2438⟩,⟨Z3758,(R (R Z7256 u28 28) u92 92),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R Z4836 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z5236,Z1799,Z1799⟩,⟨(R u116 Z2693 116),(R Z5664 u106 106),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4011 u106 106),(R (R Z7584 u44 44) u108 108),(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4080,Z7713,(R u1 Z18 1)⟩,⟨(R u90 Z910 90),Z4869,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u116 Z1863 116),Z5260,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2761,(R Z5705 u124 124),Z2761,Z2761⟩⟩,⟨⟨Z270,Z4353,Z270,Z270⟩,⟨(R u7 Z1132 7),Z4971,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5445,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z5800 u124 124),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4548 u124 124),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨Z1379,(R Z5054 u124 124),Z1379,Z1379⟩,⟨(R (R Z2239 u108 108) u123 123),Z5527,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3572,Z6925,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R Z4764 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5161 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5605,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3821,(R (R Z7339 u44 44) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4132 u84 84),(R (R Z7762 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z973,Z4891,Z973,Z973⟩,⟨Z1920,Z5279,Z1920,Z1920⟩,⟨(R u126 Z2818 126),Z5727,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4403,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z4989 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z5465 u106 106),Z2058,Z2058⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z5825,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z535,Z4610,Z535,Z535⟩,⟨Z1487,(R (R Z5092 u84 84) u106 106),Z1487,Z1487⟩,⟨Z2334,(R Z5545 u106 106),Z2334,Z2334⟩,⟨Z3656,(R (R Z6993 u28 28) u92 92),Z3656,Z3656⟩⟩,⟨⟨Z776,Z4802,Z776,Z776⟩,⟨Z1731,(R (R Z5188 u84 84) u124 124),Z1731,Z1731⟩,⟨Z2560,(R Z5623 u124 124),Z2560,Z2560⟩,⟨Z3858,Z7437,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4197,(R (R Z7829 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R Z4918 u84 84),Z1064,Z1064⟩,⟨Z1957,Z5299,Z1957,Z1957⟩,⟨(R u127 Z2860 127),(R Z5750 u124 124),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4440,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z5009,Z1223,Z1223⟩,⟨Z2078,Z5485,Z2078,Z2078⟩,⟨Z3351,(R Z5864 u124 124),Z3351,Z3351⟩⟩,⟨⟨Z620,Z4679,Z620,Z620⟩,⟨Z1580,(R Z5112 u84 84),Z1580,Z1580⟩,⟨Z2402,Z5563,Z2402,Z2402⟩,⟨Z3716,Z7199,Z3716,Z3716⟩⟩,⟨⟨Z803,Z4820,Z803,Z803⟩,⟨(R Z1764 u106 106),Z5223,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2637 u52 52),Z5647,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3974,(R (R Z7502 u28 28) u92 92),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4235,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1090 30),Z4952,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1987 7),Z5426,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2910 116),(R Z5775 u106 106),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4476 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),Z5030,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z5510,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R (R Z6859 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z680,Z4744,Z680,Z680⟩,⟨Z1606,(R Z5141 u84 84),Z1606,Z1606⟩,⟨(R u127 Z2443 127),Z5587,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3763,(R (R Z7268 u44 44) u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),Z4842,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z5240,Z1808,Z1808⟩,⟨(R (R u116 Z2713 116) u124 124),(R Z5668 u106 106),(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩,⟨Z4024,(R (R (R (R Z7593 u28 28) u44 44) u92 92) u108 108),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R (R Z7723 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z922,Z4877,Z922,Z922⟩,⟨Z1893,Z5265,Z1893,Z1893⟩,⟨(R Z2769 u125 125),(R Z5711 u106 106),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z288,Z4358,Z288,Z288⟩,⟨(R u7 Z1145 7),Z4975,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z5451,Z2035,Z2035⟩,⟨(R u57 Z3021 57),(R Z5805 u124 124),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4566 u106 106),Z493,Z493⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5061 u84 84),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2306,(R Z5532 u106 106),Z2306,Z2306⟩,⟨Z3596,Z6938,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z740 71),Z4771,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5166 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z5610 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3827,Z7370,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u84 84),(R (R Z7799 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4901 u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,(R Z5283 u124 124),Z1924,Z1924⟩,⟨Z2828,Z5732,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z322 71),Z4412,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,Z4994,Z1193,Z1193⟩,⟨Z2064,(R Z5469 u106 106),Z2064,Z2064⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z5835 u124 124),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z544,Z4631,Z544,Z544⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5098 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R (R Z5549 u106 106) u124 124),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3672,(R (R Z7012 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z787,Z4807,Z787,Z787⟩,⟨Z1739,Z5210,Z1739,Z1739⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5629,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3862,(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4203,(R (R Z7839 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,Z4924,Z1073,Z1073⟩,⟨Z1966,(R Z5305 u124 124),Z1966,Z1966⟩,⟨(R u127 Z2868 127),(R Z5758 u106 106),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4450,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1230 u84 84),(R Z5014 u106 106),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2082,(R Z5492 u124 124),Z2082,Z2082⟩,⟨Z3372,(R (R Z6760 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z632,(R Z4688 u124 124),Z632,Z632⟩,⟨Z1584,(R Z5118 u84 84),Z1584,Z1584⟩,⟨(R Z2426 u63 63),Z5568,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3733,(R (R Z7205 u28 28) u92 92),Z3733,Z3733⟩⟩,⟨⟨Z807,Z4826,Z807,Z807⟩,⟨Z1787,Z5227,Z1787,Z1787⟩,⟨(R u116 Z2645 116),Z5654,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3994,(R (R Z7525 u28 28) u92 92),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z4956 u106 106),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z5431,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2917 116),(R Z5780 u106 106),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5036,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),Z5514,(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3443,(R (R Z6880 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u74 Z689 74),(R Z4751 u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5146 u84 84) u124 124),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2454,Z5592,Z2454,Z2454⟩,⟨Z3780,Z7278,Z3780,Z3780⟩⟩,⟨⟨Z859,(R Z4849 u106 106),Z859,Z859⟩,⟨Z1816,Z5244,Z1816,Z1816⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u124 124),Z5674,(R (R u116 (R Z2718 u84 84) 116) u124 124),(R (R u116 (R Z2718 u84 84) 116) u124 124)⟩,⟨Z4036,(R (R Z7633 u28 28) u92 92),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R (R Z7742 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z940,(R Z4881 u124 124),Z940,Z940⟩,⟨Z1900,(R Z5270 u106 106),Z1900,Z1900⟩,⟨(R u126 Z2803 126),Z5717,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z293,Z4376,Z293,Z293⟩,⟨(R u71 Z1161 71),Z4980,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z5456,Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z5811,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,(R Z4576 u106 106),Z503,Z503⟩,⟨(R u30 Z1449 30),(R Z5065 u84 84),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5536,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3632,(R (R Z6949 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z748 71),Z4776,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5174 u84 84),Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R Z5614 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3831,Z7382,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4154 u84 84),(R (R Z7814 u44 44) u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1044,(R Z4908 u84 84),Z1044,Z1044⟩,⟨Z1937,Z5288,Z1937,Z1937⟩,⟨(R Z2851 u63 63),Z5738,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4424,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,Z4998,Z1200,Z1200⟩,⟨Z2070,Z5474,Z2070,Z2070⟩,⟨Z3321,(R Z5841 u124 124),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4654,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5104 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2377 126),Z5554,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3690,(R (R Z7033 u44 44) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z794,(R Z4811 u124 124),Z794,Z794⟩,⟨Z1751,Z5214,Z1751,Z1751⟩,⟨(R u116 Z2602 116),(R Z5636 u124 124),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3868,Z7469,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z155,(R Z4213 u106 106),Z155,Z155⟩,⟨Z1077,Z4928,Z1077,Z1077⟩,⟨Z1973,Z5418,Z1973,Z1973⟩,⟨Z2888,(R Z5765 u106 106),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),Z4456,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5018 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2093 57),(R Z5497 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3384,(R (R Z6802 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z647,(R Z4714 u124 124),Z647,Z647⟩,⟨(R u127 Z1589 127),(R Z5123 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2432,Z5574,Z2432,Z2432⟩,⟨Z3739,(R (R Z7234 u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),Z4831,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1793,Z5231,Z1793,Z1793⟩,⟨Z2652,Z5658,Z2652,Z2652⟩,⟨Z4004,(R (R Z7548 u44 44) u108 108),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4326,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,Z4962,Z1115,Z1115⟩,⟨(R u71 Z2010 71),Z5435,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R (R Z5786 u106 106) u124 124),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4514 u106 106),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1355,Z5043,Z1355,Z1355⟩,⟨(R Z2212 u44 44),Z5518,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3498,Z6905,Z3498,Z3498⟩⟩,⟨⟨(R Z702 u94 94),(R Z4756 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5151 u84 84) u106 106),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5596 u124 124),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3786,(R (R Z7287 u44 44) u108 108),Z3786,Z3786⟩⟩,⟨⟨Z877,Z4855,Z877,Z877⟩,⟨Z1822,Z5249,Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),Z5681,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4056,Z7668,Z4056,Z4056⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31018 ok31018)
