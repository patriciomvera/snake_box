import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s42786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 57349) (lf 57349)) (node (lf 121506840682637) (lf 7084387479601361141788) (lf 121506840682637) (lf 121506840682637)) (node (lf 1107986675685277862) (lf 134704670638142) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287332425) (lf 7969876226739257507860) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 9740205138888510980100) (lf 3260747) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15235063971) (lf 1117015864970575924) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 7453160220494521352200) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212065) (lf 792718200973688858) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5436219409) (lf 136350984929291) (lf 5436219409) (lf 5436219409)) (node (lf 58827831894059) (lf 136354877718600) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852101) (lf 101164197068808) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243913) (lf 909828290939273254) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659209) (lf 116557292945492) (lf 10134659209) (lf 10134659209)) (node (lf 62126769446957) (lf 134699570495500) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 828750301761896460) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 108864000032838) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 4228112407) (lf 1117018062383251484) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184565) (lf 134703731245130) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733373595) (lf 7305604289999667413014) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15369281699) (lf 1117012566569861174) (lf 15369281699) (lf 15369281699)) (node (lf 14161584323) (lf 828750301493461000) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 891797395594592282) (lf 6913024035) (lf 6913024035))) (node (node (lf 5570224147) (lf 136351521865735) (lf 5570224147) (lf 5570224147)) (node (lf 8633913991695816810634) (lf 136354475016278) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198019) (lf 7453367386077380771848) (lf 13893198019) (lf 13893198019)) (node (lf 130857656139946) (lf 909818391173873702) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14564139169) (lf 126452897726550) (lf 14564139169) (lf 14564139169)) (node (lf 12953460881) (lf 134702523695130) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 765688909446594572) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 972886377069330494) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293649) (lf 136350985273388) (lf 53330676293649) (lf 53330676293649)) (node (lf 103366643826858) (lf 630578718783406088) (lf 103366643826858) (lf 103366643826858)) (node (lf 15101304989) (lf 7305793441184017317910) (lf 15101304989) (lf 15101304989))) (node (node (lf 647185) (lf 131950455947275) (lf 647185) (lf 647185)) (node (lf 56628540137507) (lf 136351924797498) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377182403) (lf 7305649318299359805448) (lf 125908377182403) (lf 125908377182403)) (node (lf 57181383442500) (lf 882793494874718240) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 46732801187861) (lf 136351656099851) (lf 46732801187861) (lf 46732801187861)) (node (lf 95119232770189) (lf 1117024664284954724) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832771213) (lf 936823496263729160) (lf 14832771213) (lf 14832771213)) (node (lf 132507192090831) (lf 7969876238833885413418) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120407194837147) (lf 136354475368544) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 1103490771363348516) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 8191246158425383026700) (lf 46734814781461) (lf 46734814781461)) (node (lf 16376365244) (lf 7969903275824812474438) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 11074183301) (lf 3309887) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938193) (lf 981883680853655604) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356244535) (lf 7453151213295266594824) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 720660609754202138) (lf 15101321423) (lf 15101321423))) (node (node (lf 1433735) (lf 1035913683047514123) (lf 1433735) (lf 1433735)) (node (lf 11879637129) (lf 1117019164310814784) (lf 11879637129) (lf 11879637129)) (node (lf 127007486173379) (lf 6494019600652427411464) (lf 127007486173379) (lf 127007486173379)) (node (lf 4353927054535982596134) (lf 101166076461092) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 14295670933) (lf 1035933476472012864) (lf 14295670933) (lf 14295670933)) (node (lf 4228243499) (lf 1103492968507588616) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 7305577262904345001996) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 7969885249331675054128) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15944730714125) (lf 136355548889099) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002839869819446395028) (lf 134701583761450) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721043) (lf 720657311219318804) (lf 52232775721043) (lf 52232775721043)) (lf 3350935)))) (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 8117414157133615939732) (lf 954848888547246108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1107986125593821334) (lf 1103496271069052996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 7969885233938512265236) (lf 15101272277) (lf 15101272277))) (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (node (lf 12013887651) (lf 1117021362528796724) (lf 12013887651) (lf 12013887651)) (node (lf 106115490054320) (lf 675614717875765256) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709890961617) (lf 936849887898239002) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14026940557) (lf 864790088797028363) (lf 14026940557) (lf 14026940557)) (node (lf 90068884532267569981440010) (lf 136353669627988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 936849886690279432) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 101166210678822) (lf 1925227) (lf 1925227))) (node (node (lf 14563942551) (lf 1026937269984591883) (lf 14563942551) (lf 14563942551)) (node (lf 11216124835161333678096) (lf 134702523645972) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716473473078771784) (lf 720652913172807692) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023651) (lf 111063023288394) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204359) (lf 3326235) (lf 1204359) (lf 1204359)) (node (lf 10805829783) (lf 1116991675177533484) (lf 10805829783) (lf 10805829783)) (node (lf 1581241) (lf 134704670769240) (lf 1581241) (lf 1581241)) (node (lf 120410684874907) (lf 7305649325995941199894) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 9731940485) (lf 3342697) (lf 9731940485) (lf 9731940485)) (node (lf 12148121765) (lf 8634103147273783115830) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 7453205256490795139080) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 828753601639006240) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161191059) (lf 864791193073483830) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 136355548889174) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246211) (lf 8781532959386884407304) (lf 15772246211) (lf 15772246211)) (node (lf 1957999) (lf 972868785957175334) (lf 1957999) (lf 1957999))) (node (node (lf 972878685320429716) (lf 16644137046) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 8855301943827497320592) (lf 1103472079396962336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151171) (lf 936849886958714892) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 7453376426261984362564) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (node (lf 10625756967207516225552) (lf 1117019162968637484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 102816283967642) (lf 7674476113383164837896) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 7969885235038023893014) (lf 1826911) (lf 1826911))) (node (node (lf 647199) (lf 819740903148535836) (lf 647199) (lf 647199)) (node (lf 88859811120685952352403462) (lf 1117015865373229114) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 6272640657369000624136) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370116) (lf 891800694129475616) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 10182981059645083369476) (lf 102263641784378) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915460010125) (lf 1103458883646619656) (lf 103915460010125) (lf 103915460010125)) (node (lf 114362766885004) (lf 999873891047030792) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175194319) (lf 7969885246033140170794) (lf 16175194319) (lf 16175194319))) (node (node (lf 102815008776339) (lf 136354743804004) (lf 102815008776339) (lf 102815008776339)) (node (lf 6863008549520194945170) (lf 134702523793446) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734747664404) (lf 999876090070286348) (lf 46734747664404) (lf 46734747664404)) (node (lf 2015454) (lf 8191327255104513048646) (lf 2015454) (lf 2015454)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 15101075617) (lf 8486457135990288580660) (lf 15101075617) (lf 15101075617)) (node (lf 35738356211743) (lf 666607518621007880) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 7305649328194964455450) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1695919) (lf 136349911056395) (lf 1695919) (lf 1695919)) (node (lf 12416491657) (lf 1026937269984591944) (lf 12416491657) (lf 12416491657)) (node (lf 126457663250566) (lf 7453250292487068925960) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805726941383) (lf 891802893152731172) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117110136283269) (lf 136352327270407) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449600047) (lf 134699302060040) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 8191020978444014092300) (lf 14027448519) (lf 14027448519)) (node (lf 62129789599792) (lf 972874283515314224) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 17594132414476) (lf 8633850931400998748188) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638307680295) (lf 1103496269726875696) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 747678908983590932) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)))) (node (node (node (node (lf 286731) (lf 3326229) (lf 286731) (lf 286731)) (node (lf 1302559) (lf 136349911416860) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 1103512763743715396) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 7969930269934786052116) (lf 1794139) (lf 1794139))) (node (node (lf 352267) (lf 3178841) (lf 352267) (lf 352267)) (node (lf 29140078338083) (lf 1116998272918487094) (lf 29140078338083) (lf 29140078338083)) (node (lf 869298094524989600) (lf 828747002958528520) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1013431976714698912) (lf 909811792090742810) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11879587985) (lf 981883680853491723) (lf 11879587985) (lf 11879587985)) (node (lf 129204227498147) (lf 8486529211176512684116) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874249) (lf 1071957875511640072) (lf 57729796874249) (lf 57729796874249)) (node (lf 60480320978986) (lf 882796793409601574) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805747849) (lf 136353669611527) (lf 10805747849) (lf 10805747849)) (node (lf 16174686383) (lf 1103496267847827476) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298454544) (lf 828753600296828940) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 118759604682840) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335435) (lf 3277089) (lf 1335435) (lf 1335435)) (node (lf 14966579351) (lf 1116994973712465964) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 5534653800828964536328) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 792716001950433302) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 10537246853) (lf 3285391) (lf 10537246853) (lf 10537246853)) (node (lf 15369412773) (lf 1117024661197946934) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 720650714149552136) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7305676353091263610912) (lf 15772442819) (lf 15772442819))) (node (node (lf 12013756563) (lf 100064886964278) (lf 12013756563) (lf 12013756563)) (node (lf 26391299309604) (lf 1117021365078933594) (lf 26391299309604) (lf 26391299309604)) (node (lf 14027415749) (lf 8191246156226359771144) (lf 14027415749) (lf 14027415749)) (node (lf 62129856897071) (lf 8781442906086034505770) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269787) (lf 136354072682586) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 1103492970118201376) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 891789696731430924) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 891820485338775620) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954589) (lf 1116992775226048564) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685107357) (lf 8781280757807751200776) (lf 12685107357) (lf 12685107357)) (node (lf 53332690001951) (lf 972859989864153110) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1187975) (lf 864776894657298443) (lf 1187975) (lf 1187975)) (node (lf 15503581351) (lf 1117024661466382394) (lf 15503581351) (lf 15503581351)) (node (lf 56629748359235) (lf 7231871349203642138632) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 7305658340891777351716) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 1035930178205564986) (lf 99516339626131) (lf 99516339626131)) (node (lf 846771849111306380) (lf 1103472077786349576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 5903624713299868942348) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 972870984980430890) (lf 16040943823) (lf 16040943823))) (node (node (lf 6862900449933387776138) (lf 136354877718535) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 29140413874196) (lf 1103500667102363686) (lf 29140413874196) (lf 29140413874196)) (node (lf 121510599237829) (lf 828747003763834900) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 1071965570348154950) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 3211591) (lf 581639) (lf 581639)) (node (lf 2617548835) (lf 1035926877187522612) (lf 2617548835) (lf 2617548835)) (node (lf 11732417495893667069982) (lf 6051207670890045292552) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 828753601236353050) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731789) (lf 864785690750451723) (lf 2214731789) (lf 2214731789)) (node (lf 96768164659336) (lf 128649974693960) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259987013) (lf 828759097586614280) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720846534) (lf 828755801064947750) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10256777031044682629126) (lf 9060401224) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11745452199) (lf 1103475376589717516) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 675616916899020812) (lf 14966972619) (lf 14966972619)) (node (lf 16175186096) (lf 891820490707484740) (lf 16175186096) (lf 16175186096))) (node (node (lf 88521223397517) (lf 810733699665920028) (lf 88521223397517) (lf 88521223397517)) (node (lf 531458844581576742) (lf 134703329247300) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 65427317907527) (lf 7969786154746709934100) (lf 65427317907527) (lf 65427317907527)) (lf 3195149)))) (node (node (node (node (lf 548899) (lf 3277079) (lf 548899) (lf 548899)) (node (lf 6375612447) (lf 8634085118581622439964) (lf 6375612447) (lf 6375612447)) (node (lf 1515703) (lf 1103503967784779846) (lf 1515703) (lf 1515703)) (node (lf 51683154083866) (lf 999880488116797460) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 1400971) (lf 3342681) (lf 1400971) (lf 1400971)) (node (lf 10773132750418740527108) (lf 8412670160794827784246) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 7969687068957837836296) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 7453376403172240179226) (lf 6913040483) (lf 6913040483))) (node (node (lf 1204243) (lf 1035926879402246196) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 1117021364676280404) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979639883) (lf 936823494652968968) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962027) (lf 8191246172719034187814) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14563844233) (lf 119855827861590) (lf 14563844233) (lf 14563844233)) (node (lf 16174686381) (lf 1103489670912180246) (lf 16174686381) (lf 16174686381)) (node (lf 15101206673) (lf 828755799320117260) (lf 15101206673) (lf 15101206673)) (node (lf 2007269) (lf 972885277557686334) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 53328528793629) (lf 1035922479140896812) (lf 53328528793629) (lf 53328528793629)) (node (lf 32438948806682) (lf 6124949611188743929864) (lf 32438948806682) (lf 32438948806682)) (node (lf 1810651) (lf 936849887629803542) (lf 1810651) (lf 1810651))) (node (node (lf 139275) (lf 3219847) (lf 139275) (lf 139275)) (node (lf 125906229436549) (lf 136351924682810) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940559313576148996) (lf 6493992579054663139336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139264581) (lf 101165808025632) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 29139004465171) (lf 1035927979182309430) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292645) (lf 1117021365481586784) (lf 97318390292645) (lf 97318390292645)) (node (lf 13624713357) (lf 7969903241739952013320) (lf 13624713357) (lf 13624713357)) (node (lf 13503521126143398363182) (lf 1071957877793341482) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 85232590831888008332066826) (lf 1035951068658057312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550840499) (lf 1103475378200330276) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 882782499758440460) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 936856481612562500) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 13221568645) (lf 13221568645)) (node (lf 10805813393) (lf 8486367063997741006900) (lf 10805813393) (lf 10805813393)) (node (lf 12685058221) (lf 6124985639985762959368) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393488019486) (lf 720660606935629850) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1302667) (lf 1008892087498440732) (lf 1302667) (lf 1302667)) (node (lf 11879637157) (lf 136352327450688) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 7969741112153366380552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 765702103586127908) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12147990677) (lf 105557948629003) (lf 12147990677) (lf 12147990677)) (node (lf 3288719399) (lf 134702523547656) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 6493920523659648335884) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 891809487940730928) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539877081226) (lf 136355146186763) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916265447573) (lf 134702523826218) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 828750302298767380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 999913473465630800) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 6644097059) (lf 8634058110177997701172) (lf 6644097059) (lf 6644097059)) (node (lf 4362584112) (lf 828744803935240200) (lf 4362584112) (lf 4362584112)) (node (lf 53332622835744) (lf 828755800259641370) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 3288473609) (lf 1035922481355735084) (lf 3288473609) (lf 3288473609)) (node (lf 1400875) (lf 1053965465221333064) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 7453277314084833198088) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720617126) (lf 828759099599880230) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12282159251) (lf 126452897726536) (lf 12282159251) (lf 12282159251)) (node (lf 1450033) (lf 1103490769752735756) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 693631312589963276) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 909835988728627270) (lf 811091) (lf 811091))) (node (node (lf 103914386186381) (lf 1116991674103791644) (lf 103914386186381) (lf 103914386186381)) (node (lf 101717107859607) (lf 16443179112) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 891794094777942036) (lf 1777753) (lf 1777753)) (lf 3326221))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 90117) (lf 90117)) (node (lf 103914386137229) (lf 1116994972638724124) (lf 103914386137229) (lf 103914386137229)) (node (lf 1107986675685277846) (lf 16442523710) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12691792317210438565960) (lf 882786897804951572) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 1188989884648439812) (lf 3293515) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171361) (lf 7674521149379438624776) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179345) (lf 7453277323980437848090) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9731940489) (lf 136350985707564) (lf 9731940489) (lf 9731940489)) (node (lf 58827831861283) (lf 136355146186824) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729796874309) (lf 882806691161735176) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227529) (lf 936849888703545382) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14563860629) (lf 116554004594699) (lf 14563860629) (lf 14563860629)) (node (lf 62126769446929) (lf 1103469879568367636) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 720652910354235404) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 1071965575314260038) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 6375596055) (lf 1117019161894895644) (lf 6375596055) (lf 6375596055)) (node (lf 1515701) (lf 134704133898320) (lf 1515701) (lf 1515701)) (node (lf 122610245066955) (lf 8191048005539336503318) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 9887652990688889487364) (lf 3342687) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 99517413499043) (lf 8634085132875273601078) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235326147) (lf 720650711330979848) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 8781541976481743814682) (lf 15504023779) (lf 15504023779))) (node (node (lf 10134659219) (lf 136351522545716) (lf 10134659219) (lf 10134659219)) (node (lf 8633913990596238000266) (lf 136354743484502) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698537163) (lf 7674728314962298044424) (lf 14698537163) (lf 14698537163)) (node (lf 130857655943338) (lf 8781559997477323096102) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14564139145) (lf 16643702791) (lf 14564139145) (lf 14564139145)) (node (lf 16174817457) (lf 1103489671180615706) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 792710504392294412) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 108858631045182) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (node (lf 10625612834976808796176) (lf 1117012565898772524) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 103366643826842) (lf 7231754255613330292744) (lf 103366643826842) (lf 103366643826842)) (node (lf 1810645) (lf 7969876227838769135638) (lf 1810645) (lf 1810645))) (node (node (lf 385035) (lf 16644136967) (lf 385035) (lf 385035)) (node (lf 10846928735012479320070) (lf 1117012566838296634) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369674949) (lf 7674584199774221926408) (lf 15369674949) (lf 15369674949)) (node (lf 57181383442468) (lf 7674737335355692335136) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 46732801122309) (lf 136351656796214) (lf 46732801122309) (lf 46732801122309)) (node (lf 103915460059277) (lf 1117021365884239974) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832672909) (lf 8191327221019652587528) (lf 14832672909) (lf 14832672909)) (node (lf 132507192090799) (lf 882798992432857130) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102814874558611) (lf 1035953267949748324) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 1103496268921569316) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 891789699013197836) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577847519) (lf 909835983359918150) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454621) (lf 1008905279020531764) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244527) (lf 7674512142180183867400) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321375) (lf 6272631660065350516762) (lf 15101321375) (lf 15101321375))) (node (node (lf 1695879) (lf 1053928081825431563) (lf 1695879) (lf 1695879)) (node (lf 12416508041) (lf 1117021363334103104) (lf 12416508041) (lf 12416508041)) (node (lf 113263053914246) (lf 828755799051681800) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407143526599) (lf 7674737337554715590692) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626117) (lf 1035933474257109003) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468971) (lf 1103496267042521096) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 7453151215494289850380) (lf 7449731143) (lf 7449731143)) (node (lf 62129454063665) (lf 8191246178216592326704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888187405) (lf 136355549110384) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002857884217955877012) (lf 134702523875376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 828753600833699860) (lf 48934106587207) (lf 48934106587207)) (lf 3178761)))) (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 8117414157133615939724) (lf 85767678918684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288719541) (lf 1103500669115629636) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885013) (lf 8191246162823429537812) (lf 16711885013) (lf 16711885013))) (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 15235113123) (lf 1117024661063729204) (lf 15235113123) (lf 15235113123)) (node (lf 106115490054304) (lf 8781325793804024987656) (lf 106115490054304) (lf 106115490054304)) (node (lf 123709622460577) (lf 999900282681540634) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10805715081) (lf 98965375221812) (lf 10805715081) (lf 10805715081)) (node (lf 102816082665643) (lf 1117012568583127124) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 972878683709308936) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 1071957877524906022) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12416376969) (lf 1035944469373550603) (lf 12416376969) (lf 12416376969)) (node (lf 11879702701) (lf 134700107022356) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502259728) (lf 738667308863750156) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 972891881070067792) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 14966595743) (lf 819749695953223724) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 134705073422430) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 828753600967917590) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185285) (lf 1117018064128081974) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 7674566185375712411656) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 7305658338692754096160) (lf 15772475619) (lf 15772475619))) (node (node (lf 10403111059) (lf 864791188308672523) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 1117015867520712794) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772377291) (lf 7453376393276635529224) (lf 15772377291) (lf 15772377291)) (node (lf 62129856929895) (lf 828759099868315690) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 972878684649324680) (lf 1008926172358901850) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1466419) (lf 134702523744288) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 972878683977744396) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 7674737355146901635140) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 10625756967207516209168) (lf 1117021361991925804) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953559227) (lf 7969624018563054534664) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034775) (lf 8191246163922941165590) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647215) (lf 819740897712504843) (lf 647215) (lf 647215)) (node (lf 12282290339) (lf 1117018064396517434) (lf 12282290339) (lf 12282290339)) (node (lf 1026937276495052932) (lf 6494001586253917896712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134155788370084) (lf 936836690403262496) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10537312403) (lf 981886979388424203) (lf 10537312403) (lf 10537312403)) (node (lf 846773498580123812) (lf 1103463281693196296) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960239353996) (lf 1071931485487693832) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194287) (lf 891806191687614506) (lf 16175194287) (lf 16175194287))) (node (node (lf 120407194820755) (lf 1053968763756265483) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 134701314981926) (lf 1482805) (lf 1482805)) (node (lf 48384216432660) (lf 7305586274501646270484) (lf 48384216432660) (lf 48384216432660)) (node (lf 1949918) (lf 972886378143219782) (lf 1949918) (lf 1949918)))) (node (node (node (lf 73735) (lf 3260741) (lf 73735) (lf 73735)) (node (lf 123708011454609) (lf 8634031088580233429044) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638576148527) (lf 8781316786604770230280) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 7453223280784909303834) (lf 1843297) (lf 1843297))) (node (node (lf 7600842271574581133446) (lf 136349911965724) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416589961) (lf 1053958868151468104) (lf 12416589961) (lf 12416589961)) (node (lf 1035941177349128326) (lf 7674611221371986198536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 936838889426518052) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7822230220957683957892) (lf 136352327270411) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 1103512759717183496) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 666609717644263436) (lf 14966989007) (lf 14966989007)) (node (lf 62129386946608) (lf 108863999754302) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 15944663597068) (lf 1116987276057215004) (lf 15944663597068) (lf 15944663597068)) (node (lf 30239992635415) (lf 1103500667773452336) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 765693307493105684) (lf 65426915254343) (lf 65426915254343)) (lf 3293449)))) (node (node (node (node (lf 548875) (lf 3162391) (lf 548875) (lf 548875)) (node (lf 2214846491) (lf 1117009266290098204) (lf 2214846491) (lf 2214846491)) (node (lf 12953526455) (lf 1103492972668338246) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 936830093333495828) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 614411) (lf 3211609) (lf 614411) (lf 614411)) (node (lf 55528894275619) (lf 1035927976699035702) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 693629113566707720) (lf 1597507) (lf 1597507)) (node (lf 1013431976446263456) (lf 999883785980330010) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 14027071633) (lf 1008905279020367883) (lf 14027071633) (lf 14027071633)) (node (lf 129205167038635) (lf 8634103163766457532500) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745161) (lf 882780298319216648) (lf 57730333745161) (lf 57730333745161)) (node (lf 60480320782378) (lf 7453376409769309945894) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12416458901) (lf 136353670029396) (lf 12416458901) (lf 12416458901)) (node (lf 132504104607919) (lf 1103500665894404116) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206735) (lf 7305658327697637818380) (lf 15101206735) (lf 15101206735)) (node (lf 1728691) (lf 1071975470918910040) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597579) (lf 3326241) (lf 1597579) (lf 1597579)) (node (lf 999887088878043286) (lf 1116998272247398444) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 34638576050203) (lf 5682227753418909384712) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 7305703369191469744150) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 11610988677) (lf 3309935) (lf 11610988677) (lf 11610988677)) (node (lf 15369281669) (lf 7822284280641524072506) (lf 15369281669) (lf 15369281669)) (node (lf 55531042054213) (lf 8781370829800298774536) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 792721502327144480) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 14161240211) (lf 14161240211)) (node (lf 26391299309580) (lf 1117024663613866074) (lf 26391299309580) (lf 26391299309580)) (node (lf 14832771275) (lf 891787499989942280) (lf 14832771275) (lf 14832771275)) (node (lf 61030076833839) (lf 891813892698193962) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 50029859676187) (lf 136354072313867) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959873587) (lf 1103496268653133856) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 936825693676224524) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437720) (lf 8781541999571487998020) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 9463472261) (lf 9463472261)) (node (lf 12953329823) (lf 7084387492795500675124) (lf 12953329823) (lf 12953329823)) (node (lf 12953559221) (lf 5534689829625983565832) (lf 12953559221) (lf 12953559221)) (node (lf 52232909938767) (lf 999881587628425238) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1302673) (lf 954848888546885643) (lf 1302673) (lf 1302673)) (node (lf 15503646887) (lf 1026926274868215872) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 7305658325498614562824) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616135) (lf 828755800930730020) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108525670547) (lf 136351924568071) (lf 117108525670547) (lf 117108525670547)) (node (lf 846773498580074636) (lf 1103473177297993736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 6051198665889813790732) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 891813893100847152) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043492070650799079562) (lf 136354877988966) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3557064724) (lf 134701315325990) (lf 3557064724) (lf 3557064724)) (node (lf 119311307415701) (lf 693635710636474388) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 936859780147445834) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122439) (lf 3227975) (lf 1122439) (lf 1122439)) (node (lf 2885984291) (lf 1053941275965440052) (lf 2885984291) (lf 2885984291)) (node (lf 11732412989545260630046) (lf 6124994647185017716744) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287299617) (lf 747682204699901978) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473613) (lf 864785695783780396) (lf 3288473613) (lf 3288473613)) (node (lf 101166211170440) (lf 16643702856) (lf 101166211170440) (lf 101166211170440)) (node (lf 40136939708425) (lf 792708305369038856) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846502) (lf 7305676356389798494246) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10256777044239291965446) (lf 9328836680) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16040452267) (lf 1103478675124649996) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 6051225687487578062860) (lf 16040714443) (lf 16040714443)) (node (lf 132507124760752) (lf 936856486981271620) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 103914654638235) (lf 810733700605444124) (lf 103914654638235) (lf 103914654638235)) (node (lf 531458844581576726) (lf 134703463465030) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 52232641372183) (lf 792714905257377812) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 1117015863359963164) (lf 2080595991) (lf 2080595991)) (node (lf 16711622839) (lf 134703462809670) (lf 16711622839) (lf 16711622839)) (node (lf 51683154018330) (lf 1071938082557460500) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 1663115) (lf 3162463) (lf 1663115) (lf 1663115)) (node (lf 10773348923200854310916) (lf 8634031089679745056822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6644392003) (lf 693629116385280008) (lf 6644392003) (lf 6644392003)) (node (lf 7181475939) (lf 7674737332057157451802) (lf 7181475939) (lf 7181475939))) (node (node (lf 1543675923) (lf 1035926877187244043) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 1117024663211212884) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175256455500754599946) (lf 972852292208803848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411765419) (lf 891803992664358950) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14564139157) (lf 123154362794070) (lf 14564139157) (lf 14564139157)) (node (lf 106114751766673) (lf 1103490770423824406) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174948497) (lf 765688906628022284) (lf 16174948497) (lf 16174948497)) (node (lf 2007253) (lf 107759119401022) (lf 2007253) (lf 2007253)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 136350985158700) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399648939) (lf 6272523563778688778248) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 999900282413105174) (lf 14832853149) (lf 14832853149))) (node (node (lf 139271) (lf 9060401163) (lf 139271) (lf 139271)) (node (lf 8412526040113556504708) (lf 8412670162993851039802) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910847266820) (lf 828752500516749320) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731139264549) (lf 891800691847708704) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 46732801122323) (lf 1053942377691824182) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915728511147) (lf 1117024664016519264) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832722061) (lf 909801898499457032) (lf 14832722061) (lf 14832722061)) (node (lf 13503516619794991923246) (lf 891806189405847594) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85232590957989897410068490) (lf 1035951066443415563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148170915) (lf 1103478676735262756) (lf 12148170915) (lf 12148170915)) (node (lf 981901281160872082) (lf 7453376395475658784780) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007261) (lf 972885278631592004) (lf 2007261) (lf 2007261)))) (node (node (node (lf 10000375941) (lf 3162431) (lf 10000375941) (lf 10000375941)) (node (lf 12953329821) (lf 8633941016587685855284) (lf 12953329821) (lf 12953329821)) (node (lf 12685058205) (lf 828743704423596040) (lf 12685058205) (lf 12685058205)) (node (lf 12913148743045081579550) (lf 7305631313796454940698) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1433739) (lf 1026906486007955484) (lf 1433739) (lf 1433739)) (node (lf 12416508069) (lf 1117012567240949824) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 8191102041038283653128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65428391780423) (lf 792723698531827748) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14295474325) (lf 954868679756480523) (lf 14295474325) (lf 14295474325)) (node (lf 4228259887) (lf 134699301715976) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 828743704692031500) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 909823886718648368) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 136355146457194) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 1103489672254357546) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 720657308400746516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 999917871512141912) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 1117012566435643444) (lf 11208532131) (lf 11208532131)) (node (lf 4362584096) (lf 675614715057192968) (lf 4362584096) (lf 4362584096)) (node (lf 436900846807679008) (lf 765696603209416730) (lf 436900846807679008) (lf 436900846807679008))) (node (node (lf 5435957257) (lf 1035922481624170540) (lf 5435957257) (lf 5435957257)) (node (lf 32438747504683) (lf 136354475016264) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745223) (lf 7674638242969750470664) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 101166210334758) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12282224791) (lf 16643588103) (lf 12282224791) (lf 12282224791)) (node (lf 35737416622125) (lf 1103492968776024076) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 7305604284502109274124) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 936857586492899398) (lf 811059) (lf 811059))) (node (node (lf 121506572230797) (lf 7822239228152575868956) (lf 121506572230797) (lf 121506572230797)) (node (lf 135802102669479) (lf 134703328297022) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 972858889278570516) (lf 53332287348821) (lf 53332287348821)) (lf 3162383))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 6936696433977169445004) (lf 864776895194464284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9076626847213796245654) (lf 1103490773510832196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346977352) (lf 7453376399873705295892) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 1188989885118226438) (lf 3342667) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12013854883) (lf 1117018063993864244) (lf 12013854883) (lf 12013854883)) (node (lf 106115557105825) (lf 7969669054559328321544) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025179297) (lf 792718203792261146) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10805715085) (lf 819754097288069172) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 136355548889160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 891813890416492552) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551800392) (lf 972878685722574886) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10805764233) (lf 981901276059746388) (lf 10805764233) (lf 10805764233)) (node (lf 11215908654132681342992) (lf 1103472078591655956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 7305631306099873546252) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007251) (lf 936859785516154954) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 6375858207) (lf 1117021360918183964) (lf 6375858207) (lf 6375858207)) (node (lf 16711622837) (lf 1103512764549021776) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 7305631311597431685142) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9887652997286160605194) (lf 3228009) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 125905692565667) (lf 1117015865104793654) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 7231844327605877866504) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 972862188887408666) (lf 15772459235) (lf 15772459235))) (node (node (lf 10403094675) (lf 136351521865739) (lf 10403094675) (lf 10403094675)) (node (lf 8633913991695749628042) (lf 136354877718614) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772278987) (lf 7969876220142187741192) (lf 15772278987) (lf 15772278987)) (node (lf 129207784521898) (lf 8191291208715307974694) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 828750302433935496) (lf 16644104278) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16174686353) (lf 1103490770692259866) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 792710507210866700) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 114356189265982) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 10625756950164884652048) (lf 1117015864433705004) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 103366643761306) (lf 7305541231908302716936) (lf 103366643761306) (lf 103366643761306)) (node (lf 14832803997) (lf 882787997316579350) (lf 14832803997) (lf 14832803997))) (node (node (lf 385031) (lf 774704900767711243) (lf 385031) (lf 385031)) (node (lf 10847144907794593103878) (lf 8412724206189379584058) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295801989) (lf 7969732104954111623176) (lf 14295801989) (lf 14295801989)) (node (lf 55531914428452) (lf 7969885240535582031904) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 10182836931262867980292) (lf 864793387331960843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318390243469) (lf 1117024664419172454) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960239354052) (lf 972852293282758664) (lf 120960239354052) (lf 120960239354052)) (node (lf 16175194343) (lf 7453376411968333201450) (lf 16175194343) (lf 16175194343))) (node (node (lf 120407060603027) (lf 136354743771236) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 1103500666968145956) (lf 12550824099) (lf 12550824099)) (node (lf 48384216547396) (lf 936825695286984716) (lf 48384216547396) (lf 48384216547396)) (node (lf 16510730462) (lf 7969930297422576746566) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 12953329809) (lf 1035926877187407924) (lf 12953329809) (lf 12953329809)) (node (lf 35738356244511) (lf 7969660047360073564168) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070927) (lf 6493992588950267789338) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433759) (lf 136349911056391) (lf 1433759) (lf 1433759)) (node (lf 12416589989) (lf 1117024661869035584) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177349128326) (lf 765686707604766728) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7969885242734605287460) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108525670533) (lf 1035933476740448320) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243495) (lf 1103500665089097736) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 7674512144379207122956) (lf 7449862223) (lf 7449862223)) (node (lf 62129789796432) (lf 891809490222497840) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 144131132739452940) (lf 774704902646890524) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 9002857885867424645268) (lf 1103489672657010736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 7305658332095684329492) (lf 52232775721031) (lf 52232775721031)) (lf 3211529)))) (node (node (node (node (lf 548871) (lf 3277077) (lf 548871) (lf 548871)) (node (lf 8117414155484147122316) (lf 1008892084880998428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639157) (lf 1103503967650562116) (lf 12416639157) (lf 12416639157)) (node (lf 16711950553) (lf 891794097059708948) (lf 16711950553) (lf 16711950553))) (node (node (lf 106507) (lf 3260753) (lf 106507) (lf 106507)) (node (lf 8338730055520019054755) (lf 7822257256844736544822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115489988768) (lf 5903651732698609958920) (lf 106115489988768) (lf 106115489988768)) (node (lf 1013431976714764496) (lf 101165405372442) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11879456905) (lf 954862086109429812) (lf 11879456905) (lf 11879456905)) (node (lf 129204361732267) (lf 8634085149367948017748) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333810761) (lf 999900281473581064) (lf 57730333810761) (lf 57730333810761)) (node (lf 58830516477995) (lf 7305793449980110340134) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14563860617) (lf 1053958870097805396) (lf 14563860617) (lf 14563860617)) (node (lf 132503030849709) (lf 1103489670777962516) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540187664) (lf 7674584201973245181964) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023603) (lf 114361558171728) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597575) (lf 3211553) (lf 1597575) (lf 1597575)) (node (lf 10671579287) (lf 8633895976193365557292) (lf 10671579287) (lf 10671579287)) (node (lf 16711688377) (lf 134706147213416) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 7305658333195195957270) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 10537279629) (lf 3244399) (lf 10537279629) (lf 10537279629)) (node (lf 15369347237) (lf 1117019163639726134) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 7969714090555602108424) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 7674593220167616217120) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013723795) (lf 954863185621057590) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 1117018066544001114) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 7674737322161552801800) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 792726997066711082) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 972878685320429704) (lf 1008926169741606923) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 3691421747) (lf 1103489671583268896) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 999900281742016524) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 7969885260326791331908) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 10805829789) (lf 1117024660526858284) (lf 10805829789) (lf 10805829789)) (node (lf 12685107381) (lf 8190984947447971807240) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034767) (lf 891795196571336726) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503515811) (lf 1117019163908161594) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 828753600028393480) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 972865487422292000) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12147925139) (lf 1035930177937129530) (lf 12147925139) (lf 12147925139)) (node (lf 792728653582860428) (lf 1103464381204840456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120959836651660) (lf 5534689831825006821388) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943847) (lf 8781541985277836836906) (lf 16040943847) (lf 16040943847))) (node (node (lf 120409073901723) (lf 1053968765970890854) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557179428) (lf 1103489671985922086) (lf 3557179428) (lf 3557179428)) (node (lf 119311307530437) (lf 675621314945531924) (lf 119311307530437) (lf 119311307530437)) (node (lf 16510730462) (lf 8781623065464292442182) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 188423) (lf 3342661) (lf 188423) (lf 188423)) (node (lf 8265006124671624773776) (lf 1117009267900710964) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96111964126363120197550110) (lf 5682272789415183171592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 738675008263716890) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1187857) (lf 819749699509993516) (lf 1187857) (lf 1187857)) (node (lf 828759099600830600) (lf 136353669611592) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 7969759126551875895304) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 972867686445547556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1237015) (lf 136352327884864) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 1103463281961631756) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 8781316788803793485836) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 111063023042622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 17594132365324) (lf 6715425576528734748700) (lf 17594132365324) (lf 17594132365324)) (node (lf 34638307581975) (lf 134701986414640) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 828759098391920660) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)))) (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 2214846487) (lf 136349911531548) (lf 2214846487) (lf 2214846487)) (node (lf 12953526455) (lf 1103496271203270726) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 8191327227616722354196) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1155211) (lf 3227993) (lf 1155211) (lf 1155211)) (node (lf 55528894341157) (lf 136351656247350) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 7305604282303086018568) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 84669375168538) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14027202705) (lf 1026919677798285323) (lf 14027202705) (lf 14027202705)) (node (lf 102816082649251) (lf 1117018066141347924) (lf 102816082649251) (lf 102816082649251)) (node (lf 3837319128084159971396) (lf 891787497708175368) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 58830449360938) (lf 7674737338654227218470) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14563942549) (lf 136353669611531) (lf 14563942549) (lf 14563942549)) (node (lf 12953460909) (lf 134700107366420) (lf 12953460909) (lf 12953460909)) (node (lf 16174948559) (lf 7674593209172499939340) (lf 16174948559) (lf 16174948559)) (node (lf 1108019663920054450) (lf 130854232637544) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1335443) (lf 3195173) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 954857684640268332) (lf 1318945) (lf 1318945)) (node (lf 34088820293674) (lf 5903588682303826657288) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101305051) (lf 891813891356016662) (lf 15101305051) (lf 15101305051))) (node (node (lf 11611119757) (lf 3252619) (lf 11611119757) (lf 11611119757)) (node (lf 125906229502117) (lf 1116998273186922554) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530236715013) (lf 6125057697579801018376) (lf 55530236715013) (lf 55530236715013)) (node (lf 8634112179769926238370) (lf 891813892027105312) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7748434236364146507923) (lf 1008906378532012043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741830492172) (lf 1117018066946654304) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027415693) (lf 8781541966586139164680) (lf 14027415693) (lf 14027415693)) (node (lf 110620845065368920025317422) (lf 972878685991010346) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 50031738724379) (lf 136354072715354) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405347) (lf 1103500666699710496) (lf 3691405347) (lf 3691405347)) (node (lf 14295916691) (lf 76972793774092) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437688) (lf 909834883848290372) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 10000343173) (lf 10000343173)) (node (lf 15100813471) (lf 1116994974249336884) (lf 15100813471) (lf 15100813471)) (node (lf 12953559213) (lf 5682263782215928414216) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 6272613645666841002010) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433745) (lf 85770967367708) (lf 1433745) (lf 1433745)) (node (lf 127005875298467) (lf 136352327336000) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 7453232278088559411208) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 765702100767555620) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136283283) (lf 136351924568075) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 1103475376321282056) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 6124985642184786214924) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 972878686393663536) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618172539944263818) (lf 136354877718539) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103915996995733) (lf 1103512761730449446) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330671253) (lf 7305604288900155785236) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 972888577166475338) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3260743) (lf 1237127) (lf 1237127)) (node (lf 6644080675) (lf 136351522144308) (lf 6644080675) (lf 6644080675)) (node (lf 1581121) (lf 6272568599774962565128) (lf 1581121) (lf 1581121)) (node (lf 53332622901328) (lf 7305658335394219212826) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 5435957261) (lf 1008900883591462956) (lf 5435957261) (lf 5435957261)) (node (lf 101166882275464) (lf 1008926169741606984) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933703852103) (lf 7231916385199915925512) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071983720075411622) (lf 7453250308979743342630) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 84023517546408279781031942) (lf 123151745351687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 134702523580428) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 6272586616372495335436) (lf 14966972615) (lf 14966972615)) (node (lf 132507124760752) (lf 972885284000301124) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 86322065875085) (lf 8486313007608072929308) (lf 86322065875085) (lf 86322065875085)) (node (lf 101717107957927) (lf 134704134553680) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 891813891221798932) (lf 65426780905495) (lf 65426780905495)) (lf 3260685)))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 1106053) (lf 1106053)) (node (lf 4228112411) (lf 8486529180390187106332) (lf 4228112411) (lf 4228112411)) (node (lf 12953526453) (lf 1103512763877933126) (lf 12953526453) (lf 12953526453)) (node (lf 50033282596890) (lf 828747003898052630) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (node (lf 11611185315) (lf 1117009268034928694) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 6125039683181291503624) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 7969885237237047148570) (lf 7181492323) (lf 7181492323))) (node (node (lf 1812111379) (lf 1053941275965161483) (lf 1812111379) (lf 1812111379)) (node (lf 6862972516324592599178) (lf 136354072313942) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175328513094792527882) (lf 74773770518536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 8781541983078813581350) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12416458889) (lf 123151745466379) (lf 12416458889) (lf 12416458889)) (node (lf 132504104607917) (lf 1103500666028621846) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353681) (lf 7305676342096147333132) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007221) (lf 909835981346619454) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 53328528777233) (lf 8634031084182186917932) (lf 53328528777233) (lf 53328528777233)) (node (lf 103916399583387) (lf 6493884492663606050824) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305045) (lf 101165136936982) (lf 15101305045) (lf 15101305045))) (node (node (lf 253969) (lf 123154362793995) (lf 253969) (lf 253969)) (node (lf 1368103) (lf 8634031091878768312378) (lf 1368103) (lf 1368103)) (node (lf 14295802051) (lf 738665109840494600) (lf 14295802051) (lf 14295802051)) (node (lf 55531981545509) (lf 87967910051872) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 29139004465157) (lf 136351656099847) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318390292621) (lf 1117019166726733924) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832771269) (lf 7969930263337716285448) (lf 14832771269) (lf 14832771269)) (node (lf 132507192090855) (lf 909820588183765034) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 87421711769747) (lf 136354475335776) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170899) (lf 134702523777060) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 7674737324360576057356) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 999906876395864132) (lf 2007229) (lf 2007229)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (node (lf 15100813469) (lf 1116998272784269364) (lf 15100813469) (lf 15100813469)) (node (lf 12684992669) (lf 7231790284410349322248) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 7453205266386399789082) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1695883) (lf 1026906483658555403) (lf 1695883) (lf 1695883)) (node (lf 11208532105) (lf 1117015865775882304) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768226848774) (lf 747672311913824264) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 792723701350400036) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12147925125) (lf 105562176667712) (lf 12147925125) (lf 12147925125)) (node (lf 7449485359) (lf 1103489669972656136) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 666609714825691148) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913489) (lf 7305793455477668479024) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236565) (lf 136355548889095) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002857885867424759972) (lf 1103490771766001706) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 7305631310497920057364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 1071975465952804952) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188959098322862084) (lf 3195211) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11476967587) (lf 8412724202890844700724) (lf 11476967587) (lf 11476967587)) (node (lf 35738289045536) (lf 7231799291609604079624) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332220182560) (lf 7305676349792728727578) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 3288604689) (lf 136350984929287) (lf 3288604689) (lf 3288604689)) (node (lf 32438613270563) (lf 136354743484488) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964745) (lf 7969786148149640167432) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243941) (lf 882806693175001126) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 819742003734659206) (lf 16644104264) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 62126769446959) (lf 1103496267310956556) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 7453178237092054122508) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 972886383511928902) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 8633895967397272535068) (lf 88521223348365) (lf 88521223348365)) (node (lf 135802102669463) (lf 134703462531134) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 81370840285204) (lf 48934106603593) (lf 48934106603593)) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (node (lf 8117288054694580748428) (lf 1116998271173656604) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1107986675685179542) (lf 1103492972534120516) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1549291054346960968) (lf 7674737328758622568468) (lf 1549291054346960968) (lf 1549291054346960968))) (node (node (lf 1122437) (lf 3178833) (lf 1122437) (lf 1122437)) (node (lf 15235080355) (lf 1117019163505508404) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 8191029983444245594120) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 891813891624452122) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11879456909) (lf 819754097556504628) (lf 11879456909) (lf 11879456909)) (node (lf 90068884478223274941366282) (lf 1053958868151484500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 909828288926007304) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621357445551784008) (lf 999900283486847014) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 12416458903) (lf 981901273039798283) (lf 12416458903) (lf 12416458903)) (node (lf 11216124826914795126800) (lf 1103478675661520916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843385361) (lf 7969714092754625363980) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007219) (lf 972888582535184458) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1138823) (lf 3293467) (lf 1138823) (lf 1138823)) (node (lf 10805829787) (lf 1117024659453116444) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 1103503968992739416) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 720658410730946582) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9887652997285959254020) (lf 3309929) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 125906229436579) (lf 8486529194683838267446) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 7305631303900850290696) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 738678306798600224) (lf 15369789635) (lf 15369789635))) (node (node (lf 12013707411) (lf 136351522578484) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 136355146186838) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 882780300735184904) (lf 14698504387) (lf 14698504387)) (node (lf 1071985919098699946) (lf 936839988938145830) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 972865490509791368) (lf 16643702795) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 132504104607889) (lf 134700510019610) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 891813890684928012) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 118754235842622) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 87046201075363972919820304) (lf 1117018063456993324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 846779546229620890) (lf 7453115184498247565320) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810589) (lf 7674737329858134196246) (lf 1810589) (lf 1810589))) (node (node (lf 385055) (lf 810733698323546123) (lf 385055) (lf 385055)) (node (lf 10847144912193109417990) (lf 8634085135074296856634) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369543813) (lf 738665112659066888) (lf 15369543813) (lf 15369543813)) (node (lf 57181383196708) (lf 8191246169420499304480) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 10182981046450943836164) (lf 954865381221548043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103915728511117) (lf 1117024664687607914) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280788394124) (lf 8781623031379431981064) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132507192058031) (lf 7674737340853250474026) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073885339) (lf 136354743484427) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 134701181108260) (lf 12550824083) (lf 12550824083)) (node (lf 48384216547348) (lf 972854492306014220) (lf 48384216547348) (lf 48384216547348)) (node (lf 2015470) (lf 936857581124190278) (lf 2015470) (lf 2015470)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15100813457) (lf 136351522029620) (lf 15100813457) (lf 15100813457)) (node (lf 35738356211759) (lf 8191020976244990836744) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070879) (lf 828752501724708890) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695903) (lf 136349911932956) (lf 1695903) (lf 1695903)) (node (lf 11879620745) (lf 116554004594760) (lf 11879620745) (lf 11879620745)) (node (lf 126457193447558) (lf 7305676339897124077576) (lf 126457193447558) (lf 126457193447558)) (node (lf 127008828350631) (lf 8191246171619522560036) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136348821) (lf 1053947873035026443) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 1103503963624030216) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 7969660049559096819724) (lf 14027448523) (lf 14027448523)) (node (lf 62129789796400) (lf 936845486496284720) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 17594132414484) (lf 8486276978811053899804) (lf 17594132414484) (lf 17594132414484)) (node (lf 1499191) (lf 1103490772168654896) (lf 1499191) (lf 1499191)) (node (lf 65427317923927) (lf 7969741118750436147220) (lf 65427317923927) (lf 65427317923927)) (lf 3227913)))) (node (node (node (node (lf 155659) (lf 3293461) (lf 155659) (lf 155659)) (node (lf 8117414157133615890572) (lf 1026906483658915868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12416639157) (lf 134703328591940) (lf 12416639157) (lf 12416639157)) (node (lf 136354476007636) (lf 909808495569223700) (lf 136354476007636) (lf 136354476007636))) (node (node (lf 221195) (lf 3342673) (lf 221195) (lf 221195)) (node (lf 1351717) (lf 1116994974383554614) (lf 1351717) (lf 1351717)) (node (lf 106115221553312) (lf 6125012661583527231496) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976714764448) (lf 891797393312825370) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 14026940553) (lf 954862082686615563) (lf 14026940553) (lf 14026940553)) (node (lf 102815948431523) (lf 1117015867118059604) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 101164197412872) (lf 48933703852041) (lf 48933703852041)) (node (lf 60480320979018) (lf 7674728331454972461094) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14564139159) (lf 1053958868151468043) (lf 14564139159) (lf 14564139159)) (node (lf 12953460911) (lf 1103490770289606676) (lf 12953460911) (lf 12953460911)) (node (lf 12396716473473078771728) (lf 738667311682322444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1859795) (lf 999917876880851032) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204363) (lf 3244321) (lf 1204363) (lf 1204363)) (node (lf 14966579355) (lf 1116992774689177644) (lf 14966579355) (lf 14966579355)) (node (lf 2039993) (lf 5460866824533992112136) (lf 2039993) (lf 2039993)) (node (lf 999920078253801626) (lf 7305676347593705472022) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 11611021453) (lf 3260783) (lf 11611021453) (lf 11611021453)) (node (lf 12148056197) (lf 1117021362663014454) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 8191075019440519381000) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 747685506053357600) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161207443) (lf 954863185889493046) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 1117019166055645274) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478159274122) (lf 7969885227341442498568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897103) (lf 792726999885283370) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 972878685320413320) (lf 1035947767908483083) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 3959857203) (lf 1103490771094913056) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 101164465848332) (lf 6107586579) (lf 6107586579)) (node (lf 2023607) (lf 8191246189211708604484) (lf 2023607) (lf 2023607)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910173) (lf 7084369478396991160372) (lf 106113677910173) (lf 106113677910173)) (node (lf 12685107373) (lf 630578721601978376) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 936831192845123606) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1187979) (lf 837755296490422283) (lf 1187979) (lf 1187979)) (node (lf 12282355879) (lf 1117021362931449914) (lf 12282355879) (lf 12282355879)) (node (lf 47833655337027) (lf 747672309095251976) (lf 47833655337027) (lf 47833655337027)) (node (lf 134155788124324) (lf 828753601907441700) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 14295408787) (lf 1035930175722176523) (lf 14295408787) (lf 14295408787)) (node (lf 846773498580123788) (lf 1103469878763061256) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120960239304844) (lf 5682263784414951669772) (lf 120960239304844) (lf 120960239304844)) (node (lf 131407411994799) (lf 936842187961401386) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073868947) (lf 1080990363735162982) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557179412) (lf 1103490771497566246) (lf 3557179412) (lf 3557179412)) (node (lf 117112149942421) (lf 6272586620770541846548) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 999907975907491910) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3162439) (lf 319495) (lf 319495)) (node (lf 1335331) (lf 1026919677798563892) (lf 1335331) (lf 1335331)) (node (lf 11732417495893935505438) (lf 5903633718300100444168) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018337) (lf 6272640667264605274138) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1140957193) (lf 837764098019508268) (lf 1140957193) (lf 1140957193)) (node (lf 101166882275492) (lf 123151745466440) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166964805) (lf 8781415865796572561416) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 6494019617145101828134) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10256632915856606773254) (lf 116557292929096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040468655) (lf 1103472078054785036) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 7305586270103599759372) (lf 13893198023) (lf 13893198023)) (node (lf 16175186128) (lf 12348883006) (lf 16175186128) (lf 16175186128))) (node (node (lf 88521223397525) (lf 6862999529118679597084) (lf 88521223397525) (lf 88521223397525)) (node (lf 65425170161703) (lf 16443179070) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 7305703368091958116372) (lf 47834326425623) (lf 47834326425623)) (lf 3178765)))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 4228128799) (lf 1117012564825030684) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184567) (lf 1103500669249847366) (lf 136902151184567) (lf 136902151184567)) (node (lf 51683154083914) (lf 972858890352525332) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 1269899) (lf 3277145) (lf 1269899) (lf 1269899)) (node (lf 55528894275589) (lf 8043735279319965663286) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 7453178234893030866952) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7305793443383040573466) (lf 1859683) (lf 1859683))) (node (node (lf 7674638256168252833928) (lf 1026919680415924276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204361715875) (lf 1117019165652992084) (lf 129204361715875) (lf 129204361715875)) (node (lf 1663051) (lf 909801896486092808) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 7969885243834116915238) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12416360585) (lf 136353670062164) (lf 12416360585) (lf 12416360585)) (node (lf 11879686289) (lf 134702523662358) (lf 11879686289) (lf 11879686289)) (node (lf 16175079633) (lf 747674510937079820) (lf 16175079633) (lf 16175079633)) (node (lf 2040053) (lf 891820483057057854) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 35736342749213) (lf 981879282807144492) (lf 35736342749213) (lf 35736342749213)) (node (lf 34088820293658) (lf 6051162634893771505672) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832853205) (lf 909828289865531414) (lf 14832853205) (lf 14832853205))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125905692565637) (lf 1008908577555415098) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953868501719538221060) (lf 6272631650169745866760) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876069) (lf 999900283084193824) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 1220629) (lf 1220629)) (node (lf 26391299260428) (lf 1117019166458298464) (lf 26391299260428) (lf 26391299260428)) (node (lf 14832722117) (lf 7674755336560062316552) (lf 14832722117) (lf 14832722117)) (node (lf 13503521126143666798638) (lf 101166479114282) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 85231410240267290920763402) (lf 1026943867054456843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12282405043) (lf 134700912672800) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 7305793435686459179020) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521802424) (lf 7969930296323065118788) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 11074084997) (lf 3260721) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454623) (lf 864790090273521716) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559197) (lf 5903624711100845686792) (lf 12953559197) (lf 12953559197)) (node (lf 12913153249393756454942) (lf 828750302701420570) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1695889) (lf 981870486713761803) (lf 1695889) (lf 1695889)) (node (lf 8486322024707295297670) (lf 1117009268706017344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 7674593206973476683784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 7305676355290286866468) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10537312389) (lf 136351925231674) (lf 10537312389) (lf 10537312389)) (node (lf 3288719403) (lf 1103478674856214536) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 6272559594774731063308) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 101166881767472) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618171440365453450) (lf 136354878021734) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99517816152213) (lf 1103478677137915946) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 7969687075554907602964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 972891875701358672) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 3293511) (lf 1368199) (lf 1368199)) (node (lf 2886000675) (lf 8412697181293080428596) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 6493929528659879837704) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332622901280) (lf 6494019610548032061466) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 2214731785) (lf 1008900880973791243) (lf 2214731785) (lf 2214731785)) (node (lf 101166882259080) (lf 136354072313928) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874311) (lf 7305703361494888349704) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108012517094375590) (lf 8781415882289246978086) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10671546515) (lf 123154362794056) (lf 10671546515) (lf 10671546515)) (node (lf 1071953480082866342) (lf 1103489670241091596) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16040714439) (lf 828747003226963980) (lf 16040714439) (lf 16040714439)) (node (lf 16174940336) (lf 107764488405060) (lf 16174940336) (lf 16174940336))) (node (node (lf 103914386186389) (lf 8633886960198017777692) (lf 103914386186389) (lf 103914386186389)) (node (lf 101717107957911) (lf 134704671424600) (lf 101717107957911) (lf 101717107957911)) (node (lf 4353854988144777773126) (lf 101165002719252) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 1138821) (lf 1138821)) (node (lf 6375596059) (lf 8634103132980131954716) (lf 6375596059) (lf 6375596059)) (node (lf 12953526453) (lf 1103496271471706186) (lf 12953526453) (lf 12953526453)) (node (lf 122610379350171) (lf 693636810148102166) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056227) (lf 136351656362038) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 6493974564656153624584) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 8191246166121964421146) (lf 6913024067) (lf 6913024067))) (node (node (lf 1812127763) (lf 1080962875944468532) (lf 1812127763) (lf 1812127763)) (node (lf 8633859947400709554314) (lf 1053965465221333078) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 7305793433487435923464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139978) (lf 7674755353052736733222) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14563942537) (lf 125353654517846) (lf 14563942537) (lf 14563942537)) (node (lf 132503030833297) (lf 134700241584150) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670224) (lf 7453250294686092181516) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 936857579513495614) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 53330676293661) (lf 1117009267363840044) (lf 53330676293661) (lf 53330676293661)) (node (lf 102816351084699) (lf 828739306377019400) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843421) (lf 999881586957074454) (lf 1843421) (lf 1843421))) (node (node (lf 385041) (lf 126452897726475) (lf 385041) (lf 385041)) (node (lf 30239724199971) (lf 1117009268303364154) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369543875) (lf 7231862342004387381256) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 7305793446681575456800) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46731190509573) (lf 136351656763446) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915460059301) (lf 1117021365750022244) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027366541) (lf 8191291192222633558024) (lf 14027366541) (lf 14027366541)) (node (lf 16175194347) (lf 7305793452179133595690) (lf 16175194347) (lf 16175194347))) (node (node (lf 102815008792731) (lf 136354475016203) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550856883) (lf 1103489671851704356) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 7969885229540465754124) (lf 48933972369429) (lf 48933972369429)) (node (lf 1810621) (lf 1071964470836527172) (lf 1810621) (lf 1810621)))) (node (node (node (lf 13221601413) (lf 3277119) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893777) (lf 98961818452020) (lf 106113677893777) (lf 106113677893777)) (node (lf 7084401006900703232156) (lf 7305577260705321746440) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321435) (lf 7969714100451206758426) (lf 15101321435) (lf 15101321435))) (node (node (lf 1302663) (lf 1035913685262712860) (lf 1302663) (lf 1302663)) (node (lf 12416589991) (lf 1117018064799170624) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 8781397851398063046664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 4353927054535982596166) (lf 972878685588357156) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 14295408773) (lf 1026926274868150283) (lf 14295408773) (lf 14295408773)) (node (lf 3154468903) (lf 1103490769484300296) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 7231790286609372577804) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 882802290967740464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236557) (lf 136355549077616) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857885867424759956) (lf 1103496269324222506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 7969714097152671875092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326211))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12013838499) (lf 8634085131775761973300) (lf 12013838499) (lf 12013838499)) (node (lf 4362469408) (lf 7305586267904576503816) (lf 4362469408) (lf 4362469408)) (node (lf 123710025212113) (lf 7453250302382673575962) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 5436088337) (lf 136350985674796) (lf 5436088337) (lf 5436088337)) (node (lf 58827831877675) (lf 1053968763756265544) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259986953) (lf 792708308187611144) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 891813892429758502) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805764245) (lf 16644137032) (lf 10805764245) (lf 10805764245)) (node (lf 35737416605713) (lf 1103500665357533196) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434569) (lf 7969687071156861091852) (lf 62127843434569) (lf 62127843434569)) (node (lf 64877763379250) (lf 999907981276201030) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 103914654638221) (lf 1116992773615435804) (lf 103914654638221) (lf 103914654638221)) (node (lf 828762948696850582) (lf 134704133701694) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287348809) (lf 7305793440084505690132) (lf 53332287348809) (lf 53332287348809)) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p42786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c0b7515f812e08bc8ab515d875e1dfa871c22901d53fde8718308900302647fb46158c2a1dfa162c06f0589033640080cca21b01bc886515b80de0fb485b5159822a15a40755157822a45562b580ea93cf279c0515153871e03aa8a8c39101d52036458880ca29f11dc121514d812243628a5c3ed2169452643787e2a28f00148a2c06b00f9450e3f18084a1ef43dc12451258932449285bd0b7019944a61af908aa17321c443ec8b910f91fee04c836b01d5020603580cd0ff622dc3f18081000e42321cfc39f01d521ce06690b902e11ffe06687fb0ffe22dc45a87e310e644a426b452f813614ba8a0c07706da03aa89fc5050b1544f610e808f2279281623b8a04a13b0fb484e513d823e0fb486c513b8f4a1dfa89cc03f014544de3f3884aa26b03e42ad911ea263154c0358499226144ce035913189f21362897c0f90ac21b5c88f512d910e1632895c1070eed424e84980cca253002403f4805900a0332893c06b02e14496385851ea2471184121500b8ce2402a890c7e71115447e27f87d780d61f5a88ec7fb0199423684682c4a21f0fb4887511780d6445a88dc7e710a9446607b808580d6021288bc04300f9445607b83592139444e03590aea1d701ac875511188ee0e22887c365213b01ac86188a110860b0c00a80072139430e03587eb1036430a85bd0b7058d217e458885ea21b047c10d809108660fb40db91012217205c41150a38036033485187d2909f22844274869916a21a243cc86310f14426450882693cf279c06647fd8ffa0332852c433019a42940db500b819a164480587faa20f4374121510580d603bc04f807f22071f9c3f95101823e05ba182c433060943fe2d3864b0c3143f60488304a1f717e40d350f980d603dc10a824302de43de40b882e909b22c442650f5911e218c3fc47f7909e22843fb50d3812a041c1a290d28fbb1f7444750f391421f6a842c0cd210a01fa878c17f0915200e40180cca07f0ebc1e74847908e40fc1c250ef88321002876c429091143ae28580450101420e08290829013202445c87e4a1d30ebc21b50e78ada03aa41dc103107543961d783cca1c703348518848a1c322dc42350df84ee1b74164483f916a20fa86ec82f0fcf22d43f350db83ba090a86ac06f21a9436603680cd217205d286bc84910a60e1a86ac04100f91fc645c87f0a10f421c1c350d380ba02da868c8b9109142de85b883ea18f01bc86350b38426077c06680a113cf1fec45b87ee9077025402980b68fc3279c4fa829514391f7606687e110091f4641d88430fa21f743f188772165433e3ff80cc8faf03343fd87ff0fa21f5c3f18873216742cc04050cd819a13643ff90cb916a21ca864c843114221da863c2770589431624c85f309bd430e03e800502dd430604f8385217f1fc4429c8b910a542f604d856701d542ee85c80cca16b42d40664817916a205a85cc817216f22d43ff50b5900240c40b748598fba2162859c00909b1420e04a81fd2105204e45b8812a16301b402180f7215f01f4856c0cd210b42143f150ab91622092820d0410709426684c883aa153086c0b750a7916e20ea410c8b9104121be45b886ea14b2084851c8b90ff9428641288b11101427e4158244a127424c40141d5812e075240cc8191162210284ec16f00fa426e4099099916e1f8a84bc82d212b22e44045029813640a2849c2c321231f74421508f8d361c3a846c843019a1f7440141d9812e0762845c2770585076609581d8a1130e14843c0cd10a2421645b87faa107016c05b5081812e0762143c7450f8d0a1614282870f2941fe2c186748f6b1e9c3cb842b0f6941f6056854ea0f702b432384b10a9d41e60da81e6a0ef04dc0d3506f8f3a41ba83ac37908f141ce2d185c6a0e31e8426a85f6a0df0edc1ef506d8f2e1ed2835c281007541a62d38618a0cb11348325067847e11ea832c4230f360ee40b083dea0c718e43e050618f4e1f1a3d9c7970f65417e2218445078a0c7a82ec79520b700d401b86b4a0b30a2c1b9831ea0af115c3e0505586e20c7a829c643098615122d7c5a50b5e12dc00d8865116e1f3a828c6390a561512827c5fd209b168c2e2504b84fa0cfc18e50498aea4072823c09b0ade129429750458f3a107422983dca087410c69e84f71a5d410e81a8d4109f634b2820c83b207f22dc428503d889e111a81dc0d301ae19a281cc575046219a242dc8b710b540de22a87c0a06b143427a8d3289c701e4271503390ea40c64588818a05f11341dc83dca05b0374071803a850309fc1408794a05701e42b784e2a05315c42975027949a113c56850258ede1ddc1b7857901d5408e09485baa04318fc2a5501f8ad6407611586688f731ea43dc501b8aa6163a44dc8b71135406631f854ea02f034406f826ca02b1e5c3d387b6a0271a1c808c56b0b3d403e242811107514036437900b916e221a151c14d054600ea804c67f0f81401e3ce82b10d9d40162b484e580f2127427250038ad2167a800c0730ad2139215cc56909c50a9e15c82a700753ffe3c28ffd8c8e3fee22e87c09ff3191c3e04ff786e60c827fac28306393fce31f87c09fe31bb47f34fef8266074a7f6c5b30b6a00ea7f5c3810ed53fa61d9846108693f9e141837105ad3f963258fe38b4e185a7f0cad915ba17fc56a4fdf87020cc228ac4d50a29) (q (ReplayFast.packedGroup 6 0x490e39f876e9317262c91489aea48348d404780930f92192430d8639135d48fe48d923d875e10e291dc27d063d48e60498091245548de20e83e4a46b1e9c4ea5233872a1222918c08f011a07a2917c08f011a114447081e9847e07a2916c56b0b3a03aa915c69b0e2948a62d2861ca44f01bc43b90cb2122489686780110589488e049855f1151488604a810501d5487e3df85449d2718e43184e3f886611ca711c52f093e406270fce1f043638fa70fce231c3e088c7494e23844208741128e22a383044c8e04e3f843e087471f521d8fe221c290dc49909fe482a8aac22b0226455290cc06d0be643148198174a42f078c04f446d86b611dc2365215808a03e4285807ea4271aac38f521186b611dc401886108d9483e320820ea41b0114279920b89b248268a4807ea40f0dbc3b6856d0eb14816116812b03a1480e3128feea403027c8d58244a3ff04c41dc81d0a3fb11dc10b807ca3f710640be51f984420fb40b751f7824a089c0f781d0a3eb07440ea81330c55435e194827321ad47ce87982c4a127023c0378365043a424a8f8c04300fd435635990d4a3df184433446e38dc61ba43ca51ed8da213a28f5c6450f8147a625484a70f29429604883612149479e22d83dc9fef02441b084331fed479631f8544a3c742641624f6d87da440440c82c29c6f0fb408d9129103205ba242ce371ed9080624287c083ff08040ff87c0a3c315a427551df8e921f128eec5a50c2d476e3258244a3b30edc1ee51d78aae22a28eac4810f81474e01f850523a301fc8e7d103014147360f080a0a3971a9436451c988ba08328e3c73f0e4547163f780a0a1c701d4871519181de46428e1c61103754706343826ca37f190c3e051bd886608740db51bb88ba0d42425c273060e212c14d51b98d561c928dbc6730b1546d624a84d68e831d0407551b3824605f28d8c03709c546be12291ad814246ae3f8882ca35344f426551a78aea13aa8d2c57509d1468e3528724a343202c3f9519f810a44842c5519d8a1e19cc042919ba1ba09128ccc49d232f15d427151618fce202c40b916100fd46562b49186a327190c2ec5191807e45128c7c673048946360b890310fb1462e1d78434a3130d243e05187893a138a8c2c3b3086d460e0b88813100d46062f98174a13f22a484f512d915244b28bfc5c3028d101e1938406a2fb1c9435286b3057545ee21881b685030a0415d51798fce01fa8bbc57709c945d624a84d8a2e715dc07550d786ae435c1835171910e162a8b7c05d020a0d248b6c1ff016d45ae04f9169a2ca1fca8b3c7e7010945963f39144a2c71274265484781220ca41398846a2c3051c2fe8170a2b3426c8a2513f8c7e09b289ec4a309421e5289cc21f115144d68a2909b215143261d683cc909720dc42550b781e6012419790b6880f076c05b43ff87fe1e3420350c1a1921362820c06f2081211e1ab8846a16f023486049e7811a279a846c06f211942ce03790b68b5f03c485945ad8b5a16ba899c093226944be1ac912e8fa301c43e850b1842a42c2151c15d05450c160488304a24f03ec89f511186b64442892c093224944762b2865aa22b0d9489e50df80e2437a862c55d218944160469104a06b08548b048b980f2456245bc215224d22d610a91149167155489948b1811a44e2455c50f2069020e035808280ff01ac03f41b7811e06da161c06f0585028e04680a2814f0234053430781220c1a0dcc08f037106ee04781ba89b701c426d44d980e2136204fc08d013d1476049851c89af01c426b44df80e2137a26ec07109b90b2603782c8858f01bc163417580da05d20b8c06d02e105ce036817282df01b40b7451b8126146a050c08d0141029604680a486130244184451f8126147a3eac8b50fa9229645a88a4912b22d444a4837916a20da405c8b5101522a645b911c8f9f22dc3e748a7916e22aa43dc8b710f5218e43188a89147218c451489990c62262447c863111d21b6431886c91432284459489f9142229a41cc8a11071225e458889e90cf22c444b4831916220c23e9c8b90fa520d645c88668fbf22e441a401b8fbe006a3edc7db00351f663ec801a8fab1f5400d47d38fa6006a3e7c7cf003501f607b806b00f944a60379128a153047c03690a8a213084c88450598132416282ac09920a91ee63cb87b8a097026482542b980f20ae2801c10f2005404e08990128d971e6436543e18f3a0f821f1c79d07c53fc603b8ff085af01dc16b432581320c9218ec09906390c7e04c831e864302641904ff581323fd2191c099064517663cd85d882fb01d40be40b7812a02da364c7990d911b3e3cc86ce8d9b1e6436645df8f36177a2edc79b0bb5175e3cd85d68bbb1e6c2ee43df8f3a0f7a1f2c79d07c90f763ce83dc8f6f1e5c3db4fef812e3fba0e9c09703a5074604b81d083af025c0eb44e780f2139a274c07909d140be3ce902ea05712948154fe780ee3f9a423c847060d441e3d1877e80fb441c03e5109811e04740ee81b6a1ab1ac401d420781f24352102c2070f7e0812429c35b01fa11dc1c2484990a62122880c21d00de0fb4880501f8d0e407a275c07909d5213639f87ca904b213441250c3a1862186450886090874424421508b8f7e122271bcf0107da38da442c8631109207e45b881ea083422c17f9040a1e7006c8798842a2c3) (ReplayFast.packedGroup 6 0x4d163d687c4a6871dec1e8534189664cfe34d86c0a67b1904348533b881e4a8299cc7af0f9117063bc85c10d894cde295854ca66b1a8c36453338dfe4cc634c86c0a4e349c41e7532f8d3a1c3a996c45d016a0d3a995c63f0b3202b42a553218c1249ca98ec09b013246e298bcccd1dfa13cc77f53099de23c043858f0aa60b10e4981c09501320e54154834ca4cf0aa41f2443988721ed44ab51e3a3c601fa736c6490cf135ce3a292688f6f3cdc6d7832b1ead10e6214843925361eda49bc42925351ede21c87b70c7e24dc98289b4926f240c98188eb076606d449b92ed13b524de31f89030136007c04c8031012e468c98b89c90e4a1e6c35587c112fe275c22986ff124e0aec14a8e6c88731edc1d987b5126e39944da890301ba033c04d8095003e026401886430872276c8d187231392152c98a859f08ae114c3b688eb124e0aec0da82951ae510e648182ff0c8639944da879b087206d482b88ea9ba30a541984d998f461a743bf49378f6a27042148997126e25fa143c7ad050d24ee3cf87c6926f180449b809b012a17142e384b1096604dc2a689c924ce191c493814111d524de04d80970b42169474989b49267376c4ed4931865e3662497c7a920d9241e2c18764919b1e9c83647b78852026c04b87b7126e24ec4998e65125e24c46e892990c9204dc31786330f7e18ec3c988cd07be05044834dd1812a025c2fd85a30cee08d42e38137040a23340ee8dd09277025404b893b119a115c990893b119a115c49b8095012e24bc4988647041a499609b9298927706d498e89368f6f250c21487b70c7e4c0c46681b50f2e24ec47647b78852026c04b89330c6a18c43c5860d0f6d399e31f93089277026c04a801f0132025c73c8d7705fe0cb449d8e6724ca45f2994c26903514c9e1348490a62f026c04c91a3012a00cc00f9316a64b0ecc97653238c8e152a990c645263f096c105531da1fe24c298dc6690f954c6631a9304a62f132c2a653158f361f02989c2ad06994c4622a809501320e741a7530f875a0f3a981c457012a025c981530d8abe1ce44508802a6170a548724edb865a0ca46d14d8b9b160cac76d5309813602542cb854aa60f1a6c36153058136025c32f862ea6071904131820a9ccb026c04b86372601398e09b83ce9ae7025404c80971ae6398c1958e64a60316c431852ff8c9218626c1c4591b054bb617f8438a43712c43604e598ab6486a21bc3b3086d376e04d8099238d360e15483509af335e49768ddb03c2360a6bccd791cb1374604a80971cae35dc0f18dd0a5fb1e749324437836a10da97dc59f0a954be601f807f220622c297bc25b09154bd604a80970c82097410552f388c211ea978c02f01b205f2949c45525254bbe2d285c69ba71cfc3b94d799ba6078c6bc52ed83ba077c6ae4d8783c2361a975c6970efd4ba687592e7a13605ba972c2ff08694b8e144828b0f294b860488357100542e62ad849909be42e428f52df80de09c43e752dd8abe126436e84dea5b7047c43952d98126157445452d786ca089486752d581e603f461a52d38cde19cc69f52d182ba0f92967c111259b08ac07552cb8aee13a2964c36b06724b1e13e831ca58b169430c52c38d361b12960c38108f14afe34c869d1551482690484d6a57b044c0828d64a5771d8438590d6a573184c28d47f78656027c3fb90fca56f42ac3fa80a0a547012495152b5a24216328bfc04f22fd1cde3858736a5671c8482348098a12170c404807ea563046c08f8d4e901320240a352af82624202956c7d30fc921ce0368872a217046c0f0821b036e442c0b85137a26e43f2955c06500754aa635692a78f621e52424c357070a212487e430786ae09cc1948306a54b158c36984d8a5470cbc05190bfa17e0e1a93ec22d025605f285dc56f24f905ce10a90bb02e54a861db845b07bd4a7e1df8440a53b191c05a820ea537183480a52998b4617ec2e352978d321dfa94ac6990d854a4e1ca8490a52310ac80a528f82b20f7a946c2a907b94a2e0b0841f07bd4a2631e87c0a50f18f42eb5285824a0742941c4b10b894a063c786c8a4ff16c42eb527d894a13aa93dc5a30bfa171a93cc295066949de3c486caa4eb1e4436652738c6e16c42ec52718ef61b02937c3b9088d49b62d885dca4d70ac41f0526987461dc2933c45305620f92932c4530f81498e1db83e0a4c3130c366525f862640f292ec6a50e3d496e31c852b0c55496631d81c70c59495e354803aa4ab0e8c248525382ca1772928c6a90d4e00ea927c57b0ce949362a7924b846a49262bd867ca48316c4315523f8852123a1cfc38d073d48be22787c093771d2c3a480eb04a2167434849af8e9603aa128c26104a203aa4b1c5970c121a32470c15b0bb11c4e1c083328c3723844dd89630c361c4c4d749d5828207aa389c8e11376197c4ea87130c55275647089bb0cbe272e3c587c88e2723844dd865f0a56272c04980910e26262e39487ca92c7023c04986350c7a262a4a7c3130e41246e39487c691c3490430d89af13aa258c48d894f245e1f043c3923111c2071c22152358d4a1b2a48dd2350f82023c048843924620ebc470845b12352756920808f012227544a792350f82114c91f5235811e02443ce923e93ab490422587c10f2e275230dd235011e024c30d92478c921f22922c3130881))) (q (ReplayFast.packedGroup 6 0x33e461e85ed0126156c078817319e536b6016801d0f361e642654d4980f201cc6a18d3109f63522686d3c10df201cc6d68e190d06066c6864e198df236b470c8ee700e6066c68753e1838e3f661df84429dcf01cc27b93e09c3336b470c86f89b5b4f0437c8dad09e6142c28284b100f23b9c3418fce9dcf01e40cd8ee69b5b4f0437c80791b5a1a0c0cd8fd91ef64fc627f8f8c9fb301e427c8f7f8a223e0275bc5111f6136b66d6819b032a3ada6d6c0791b5a066c7bf4dad89f213fc7ec86891b5a174c7de4dad9f7a03dc016801d09961e6429f87c1033623047458c6b1b594fbe68784f11a054f069ec8c56a61b142c7e54e1980f201cc0cd8d049bef37dc28785111f9537de7e285131f8d1be603c80730df2317c6fb8e071c1714447064df78df24f64039807918be382c70685131c121a0c62bd39913791be69ec80e301a201dc03a8c5709f213cc27f84fd1c2e384c7018df71bd2373470c8683117a167c298853f1c1e35ac2ad93a3007e03bc4dc86dd0df2386a635c1df1d3d319e63284f518c5315e0398c6700ea314c62d93d918d6315c0d08c6509ea17b46318687133531ae0398c6700ea08d40d38c6b0d064c32635c07318ce4f6407180df273222f44cd86690c1e13542d8863713721774635930da782318a635c07500e6314c10a807718b2038c06880690b3e1d6c3a285310a7e31ac6308c2f06ce03c498653ed90ea432c81890cf001e05c29f5c6d713a54f66335939927b24faa6a5c4f11a4534a66a584f11a514fae2e88674a7d31a8c36553e7809216ba9dac64727694f9603982f0a7c71e749cf53e1833634229ebc87d10794f1e04990b0a76b108c0b546f98eda37cc1ac86f90342378237cc069042a42ba37ac6f90f121bd27b9cdf509fe37da7b1c0791ea73d4c28984fd1f013d4e7be84ff1f213c6678c850b09e63e0278ccf7109fe3dda773cf7b09e63dca725c01309bd230606f8029003a07dc9af844d02d517469cc807900e623042e88d050a1e4ed47be8e4b1bea174c3074e4b8ba201e446080751c6a01dc77f85850236392c3f1881323f23daa763cf3306563d4a725c07300f2341402091448ba3230403c807527c217446e593c71c95174646093d727c2144403c85d11c193a7e01f8dc1a2d202822e8d3990b0a23049eb93e30c1e16f40d0850501be01e4014804102364f1c7638faf0b9a17448d08dc11dce076c0ee8e9f0a7218ac0e94ee780ee01e478c8041028e20343f49117040e3b9c1728f62a343078c8d053c7a7ae4e6446093e127c6183c3cd81a10af6038c06f86690c6e1f042d886370bba034400e93e527ce14e405b844f278d4f9e03c854b0c4e239c72dd3e71cb607846c253e783c607746bd53e588a24f1c313853904094f8e288850f00f23f2a9f0d3d70a22143c460807903363f2a9efc81302dd4f7634b86c0a7b714ac38f417387da0d940b953d7a7324f5c9ecc5ff13494f5e460807300f234c49eb807719a601d463f857d0b0a01a4697819b0342317c653811b042a4f6485a83ed1a294f6603b807900e6334c1b28d14a7af01cc03c8b5f0126023c6958c950c4e4f329e9c0b50a9d4f16138938a9183160c9e284f709ea13e42be858500e6343c6a293bd033631a408d807309ee01dc27c8cdd277a13d46a288c103424eec10a93d306ca34729ead3990c1d4f1627c84f70afa16140398d0f00e613dc03b84f919ba4ef427a8d450336068463493bb023608549d18d1d00d20fb41b290b5278a135445f53a38f5a4e8a9e9c07300ee337403493d1a16a0fb468e53cf8932146a9e6c0df0052074c9b89080a79716942e253c988c610d29e3c63901be00a4749854b03f20742491c8ff12460a544e24c8da78e30d40f08c8ca78f078c0ee8c32a34302848d08146a78b22ec43953c380f201cc68284f71a1d4f0603c807318d213dc62f53bf88362332905c019000e482a9dec07900ea01cc64484f718fd4eee03c8073196213dc65353b9875a36629d6c45127594ede022807f097220d43f253b589f214147b853b3a43a028220bc7ab082e41b2906c495241925de4bb85fb0c0225c24bbc9770bfa266a6a3c07900e6351c36e8d2ea763446c1c353af859220640ba529d88ba4a729d6c63b038e08229d5c37905e14ea61d693a78b4644ea9d2c11b10e54e8e03c80770e8a1be29d0c44d0f814e7e22d8ff8925311dc1f68928a73b112c246539b8c761f029ccc7a7272f10bc836539580f201dc9c9c6a30ded4e463d09296a71f168c838446d842e11b29c6c359244d4e2e1ac908c8fa31f4416253898f1e1e4c1465387877e4e162278442a707125427784d6a70309c49bfc36705894df62c59179a2f2222a2edc025005a00cc01c8fed0bb54dee434887ea6f315dc27553778d561c9a9bac11d03c206e2441c7af0f8d209e31290808e6b147439a88a111051fde219832b104e06dc00280150fed209e41390ab109e1fd41828007013d4dce05b937188a23fe29b7c61303751fde1ab87f6a6db086c08f8174a6d704140f880b6a6d312b43ca536786be0b229b2c36d067a0a0c18f5363825e05f29b0c22102e94d7e0fb9284a6bb09ac2cc8690a6b71174105920f26b3049484053578cbe1f229aac25126794d4e0ee847ea6a306d4976534f88964a7a9a6c1b50c314d2e3d387b2a693112c3e053478e8a) (q (ReplayFast.packedGroup 6 0x264c27c93c2933720744518658932701cc03c8d051efe3dea29bcdad0baa0f6403c863f0a7a18e429b93cd1336264c6fa8f7b1ef23a1c3098195135619c475a499b80e636b431c93cd0a6e14f431f8d0918b6341c6488613032a26ac3388ca0932736b431c93cd0a6e14f41ec807509f238e47c28e890be622ee30989988bab22ec2ea8993133614f403c8073134234142848f70934313f42778d029337264c2ea88bb00f201cc6858f7d0a7a13cc7ba4993917618fc2ea88bb00ea01cc29e86430c8e266c4d08993034e10b480b49a180f201cc6328e0909e638024cdc8bb0baa1eec3df9063279a150432386430a7a15ec1ec807500e600a400e819302d6109c20f89931342266c2f98c8509e6390a4cdc99b11aa2574633c23f0cf9264e4bb89931301268603c80731a5e3b146df8e9d0cff03dc63545d591760f643248079005200746a48c671342064c776867f19fa3f142828fad0baa4ed267ec07900ea25dc284850f1f56391c2ea85e9130126860c986929177120403a8cfd1a8e13fc27e8e5107b2268467e8d4709fe13f479488bb1ed13ca603b8f289a8f33f403c80751a8e384672485131c99371e7b085131ec9351e67e83d91342351c6e386491c2217a47e0c42f1349384603c8e111c1122ee2b08069044617cc45d8f6381f20d6445488730fc6451a6e3cf6300ee01d40348fc109fe1f7c7b48f291ca214c429f80f906b2088c7ea8fcd1b8d3f067b1807900ee01d40348f611c923c5c76680f904460d64298853f1f8236fc7e6d2d9007e3e3e3f191449ec701e428984fd1ec6266c3378e0d03263b227b1c5ff1dcb10bc4de4d479ec633f603c80731f1e351c4d083d91dca33f40c992d300f201d4039930c99fb01e403b807500e601a467e8d2f190a33642b082231a8a13c436b8d250a6214fc69c8c4b218a03cc9c64ee587b219247088d469c2f13ec2838d1e9c23064c3474d4780f201cc70849a180f201cc4d08d471c23317c63284fb18d1351e4d08d4709fe13f470b4d4780f238242898e0c98cf01e46338d471c12143c7034d4789fa13e47084c6780f201cc6338c5e93430f6424080791a8e3d4c32480e301a201e403b807505ca064c347859f0eda1bd477284ff09fa3ca47288fdd0be61b744d04ee580f201dc03a8ecd0a624d7c2898ee51d8a392478b8fcd1f9e3f029afc07900ee01d47e88ee91e3639347648fc31f9f15941b393c69a8f192407180d100f201d40398fcf03261a3c2cf876d1a8e34bc986cc7f194e17a4337899a9a8f01dc03c86f500ea01cc9698c8519b2351c2f989a0a5a701cc2f284fb133619bc6584fcf80f201cc7c7cd051a1613ec6874d4980f235247c784fd09f23e2a7c7cf7d0a1e3dea776c07900e63d249f34ecd9d9a3eb42898fb09d9b14249864d0d8fbe305c2848c048fbf13cc27f84fd1f751be660a8505180919fe324807900ea01cc6538d2f25a631fc2f4899a890301e40398481115619fc9fa8d2c8cff13ec27e8d40890312043ef93f4890301e403990431a890f669ec86f9278234341ec867f09f213fc27e863f27f23f5c27984fd0c7e3f3c27f80790f823e3c7a980e101be034403b807509020b947768ecd1e52394402180f7042a45143f187e9214e20c4122935f07521db47ee86dd27014d7e227834726be371c0ef8ea4a7f30f6433f84fd09f21be49e08d0d27f23e2c0c98694a7fb09dc84653f98df24f0468683d90cfe13f47c784ff00ee01d47668f291ca23da407b821506b242747d34f8f8d0e064c7c74fcf9b5a302a7a4c4fd0fbf13fc27c8fd68cff34341ec80791bee4f0468683d91f9e01e403b80750cfe1a1c9fc8f7d1c923c5c7628c1701ee08547e587c10fbe3d841ac909d1f411f7e03c848105ca3b94021807900ee3c5c07080d1228a1f8c3f290a70fbe3d241d4876d1f9a1b549c04f4984e20c9c19d829b1e921bfc9fdc35f218d4fe61ec8513278234347e7868700f23b247d1807500f2393410a80f700ee443c78d49938bfa264a9fbc2f91fd13f3e03c8fc90a263f3a9fac0791bed4fce110909c87b3343403c807307b2410c699807900e64f9e8218d4500f201cc82184f51a81352603c80731a0a342c27a8d0887b34f046868d4900ea01cc34383d903594f9664a93ab889e0742773c07727c9326e69984ef1a4d0f66686807900e60f6464d8cf99a5e331669284f11a89326e1ec807900e6326c68f85071a65326e0398c9a995b2d9427d8b5e993713bc27d8d2687b34f0437c8d0d1a921a1c06f8029003a00ac298853f1b5a40241ec8c9b05ca3b9c662816b09860aec19f844f26be32b2662c0e1005611740fb8451063a32b603992d500ee01d49fb93f3190a33646568c4b193233b49fa8d1a99371be49e08d0d1a9214c429f8dad085240242cb868701c2037c06893ab19f24d7c77383a9067601dc039806927ee326c66c8cad1a72312c6628c9927ce346a9fbc07900ee01d40398c7f19a6329c6228c9519ce34549fac1df2219326e03b807300d213ec66e8cb11a76313c6638c9b1a3a4f9e1b293e69dcf01e40398ee699f30384068844f075233e29d5c07700e64eaa9f3c0930ab64f9a9f9c07700ea01cc27d8c8919ba32c469d8c9b0bda0d6410a80930ab64b6a773ccff19ee13ec67e4e1988aa0d4a67cc07900ee01d4039806919ee332c67e8c9f18ee) (ReplayFast.packedGroup 6 0x328607f807300f201d463f8215023605c440b882f102a434403b8cd301be00a4048835f04ee21cc87e857d086209140e881dd1929274e0398079194e038c068859f0eb6274c6508047009e311429f8d1e99431fc4039807900ea31fc08d807719a601a44c08c450a7e347c29a8c5d1a56339c648c49713793176068801d016e0c9c03b807900e6334c19e8cf706b203f41c3498183c626024e9d0950fe201cc03c807518fe329c08d807719a604dc0708069003a00ac0ed929d1332311429f85351a3e34ac0278497028a26f404987d90796339c138831f1982472c15d49bd812209dc3e94999808e260607880a092ef01e40398949034234ba4a4c07300f2037c06889490c02170c68f89771a16260431f826d085a26f24c0c07300f22d7c3e0807300f201d463f811b00ee334c06f8029090632840b8881b10c2260464a81d1086234541b283ed08e52606039807900ea31fc08d8171102a42543f8801d00ee334c068808f1302311429c853f016e34ac6968343068e154c67b8c5d02024b6a4c0c11b008e442c0f080a7028a10c419383cb08bd25de4a4807900e6170c68f86010c8e26044bb807300f2311409b8ca7041e03c4631497784ba25da4c0c07900e614fc4558d2c929301cc03c80750bf204dc06f80291302274c6228949192a074c0f881a6929301cc03c81371302274c6228b5f01a2007464880b711aa34c44cc81b5245e2522698c07900e615042a18d2d0a02347a685c07300ea17e483b4c9180e601e403a89d3188a17e409b81a700e601e45af81fe93a701cc03c807518fe046c4e98c950436460c68149d3808e01cc03c807518fe046c03b8cd301be00a40e981db028e201c4098c90930317e49398980925301cc03c89d31a5a24a44558d2e9a07011c0f0814699fb202c4114ca180e601e403a8c7f04423452494c07300f234140d081731252274c6504c6380e601e403a8c7f042a046c03b8cd318c6091441788171921318e03c807318c5328603980791a5a329c07f807518fe08543358b5f0c7e1f046508817105e0914631c1e318c63112650c07300f201d463f811b00ee334c648d1f91a29318e06f80d100f201cc014801d03b607749f280b693bf078c8d749d3925205cc09b8c630c1a165c03c80731a66277c380870313a627143d6939498c7318c0398075034d31ae0238c6981e24682631c07300f201d463f86870d1634c42f48d2e9253318c07180d10b3e01cc03c8d0500ee334c699842f274624a469a86d513a526ae3c785dc925301cc03c8d0500ea31fc4d58d2f0342329c63180e301a2167c20c842900ee334c3b68cf712523452632c64309864a042ee4c6380e601e4682842f00e601e46968d05135634bc0d08ca718c619c44de4c63a73217444de49ab8bfe315a33fc6d706b203f491384df002600649c545d580f201cc33f85d51a3d19fe6308d2709da35022eacd2d0a0634ca0b9c67f02e601e403985d527de34122eac67f0baa01e403989ab0336317a62ec35918b9318627b8d4a935705cc33f89ab0ba931761af8ce098b731f4629c4f1191126ae4d5807309e2066c62e49ab80e6066c63448b587da22d24d0d19b228919fe629850b0cfe26ac4d080791c1926ae0b989aa98b30cbc0514c559d6e3eaa629c07902e619fc7b885d5033637fa4d8c0791f6126ae03c8f188cff05cc03c8f190baa05cc27984ff0336380a32cc6551146207229bc0751c8905ce29b85d5033605ca1ecc07500e608641118c6e82e70f6433f85610baa01dc03489ab1362314c2f9865909fe384c6f485310a7e1a2c7078d6b1bc2024c07781731bf919662f982230cd6158403b807300d2318c62c8c690a621b5c63090c510ea225c32c4c5380e601d462949b180e619fc1ec8075136217cc629cc5309fe37324d8c9ab07b219fc29b85d5136213fc4d8856101c6034403b807500d2384c6f48dcd0a6214fc2cf82231c1e35ac049849918aa4b7470d876d1ec637ca62ac0ef012601dc6f480e100d200ac43890cb10fa1fc4867851d11620d7c3848327063e37aa4d8c0730ac2037c03b807500d200a46318c5318b214f4298853f18c2126463486d7218a21c443e851b0c22184c62a899303a6068410749ab8cfe01cc27c84f718d11f763ee858e8cff01e4039867f1356381c7058c5e935714dc4d0c19b0ba9230617f8fe88cff14dc2ea83d91182066c34480791b5a1f04345867f1bb9264e06f80292102261622881d28cff01cc03c8c5f00ea372c07b82230cd6192406f85310a7e165c7028d610126157401f867f1baa26148fa81db235d2616039807918be03dc03a8dcb00ee379407080d100d210c4225844f075237e46f783ed242123062ea83d90c9214dc03c819b0a62381445d8dad0a7a1734315860b136201e430993cd1ba922ee217860e8a6f36b425885d50bf20f6403c85371326268429888bb1bea261446087c0930b01e47bc86491d0e18bc30985cb130922ee4c989a10a6214dc0398dad07b2192403a89ab18b631e468385f30f822304648862f117526ae1ec8561132614fc29885d501c6034403b807500d213fc7c48e3d1e1236bc04982230be603bc4d5859f18ca3d8c7ab4c6580ee3c2403a8e3d0a623e24034876d1f2a0d9c9f692dc935718344d249a180e6175403c85d31ee6316a4c9c073132626849f88d089343)))) (q (q (ReplayFast.packedGroup 6 0x392478b8fa106b24fca243c8db090d25de62a85050a163f1a47ac2e50d95121e243894911ea01e407080df01a201dc03a8029034237dc3e089b104da47042cb900f0676113c0e889771c3e144c78d8e4d1e9638dc7d149b188ba076c03c8487129223d4070807700ea00ac3e081f308a20c744bb85131e3639347a58ea1221a3e8a4bbc07900ee01d47248dbf1f423c5c07788ba91eb01e40d088f49293037c0688647227d23d66fb853f1d99236e03c8dad183612062858c04869322f41a488db00f2120476448db80f2361407780751c4a01dc7558ebb1177088488744818a22142c761853f1d7d0d2624085d1117a14441a4817301ee010463f88ba8ba319ac2e848bb80f201d472644818692236c45e817300f23dec03a80791c8e085408d80f7008212048a289a10fca19ac84a81470b7a22ea1a4c8db117a05cc07b80df01a201e403b8075005200740ed81e303ba0d2478a8e471b7a3a6c10a80b703a20c9c21888f521a60cf47718f47222e09c41af913691eb01d403c8e4700ee3c5462e8976869322f403c80750a22393445e851100f201dc78d817303b622f428888f503c601e41a48dc28df318e42a5434981be00a40e9834911b622f40b980d1003a02dc37c90d3067a1444282807918c626c429c89491dd23d2c0498c909363144428289b098c701e42ab8553129214e43138fae929301e47e146f9842a144407b807918ba1be463189490aa63f0a37cc0df0052074c31c80790a721be43e04c63812642747ce4c5d80f20d641b28f589293085407b804100d242ba47ac1dd00f23a821a4c8db117a05cc03c80d100ee01d400e894911ea076c0ee8c630a0a144462e8e5b1cea3a5c05b853906860d2474c8e7d1cd2024c2a98e2119230d7c8584c6380f236f44948e9a91eb236c47a866b117a05cc07b804100f201d46318e4718ff08544d04c63917a05cc47a89490cd603dc020807900ea144462e91450fd220c412282150426388262ec0791252370a4a4c8db0f7e23d4348869502e604dc06f8029013a078c4a48451040a420431390209293183447348d98ba2236247ac8db129223d445e817301ee010403c807700ea45143f1881318ba3c547238e9b22023e7a62ec5d11dc923d645e8079125223d46de85111b8525260b9813700ea01cc0d248f582e6078c49488f5042a22f407b804101be01e403b80291292174478a8c6303a210f462e4c6380ee01e478a821501ee0384015845108ba0c7462ecf4706be25de84e8f9e9293085407b89a091eb05cc03c80751c6a391c6b785d111e924a606f80d1005200740fc93ab016d23d6070807900ea00ac0f188d908a2117418e88f51c5e0cac1968e3305ca38a246dc8db042a22f40b9807500f203dc0208e4d0a1639048a2853f0fca35bc3f8898091b722f40b980f7008201e44a4892912ee317446d87c10a7a318c2858c7f0fe626046e14c7f81ee01048b24c6380f201d46db8e411302046c3f98f97102e47e246dc13700f201d43cc87bb1b5a2e6c6028b79041e046c0f191a10966236a62ec0790a7e15043e0879b0f2e3014284860f182d25de45e807902e601dc4bb8d930a7e3c342858f1a92ef01d403c80771c5a046c07b804103c626048d087f30b7a45849ea8f16925324a445e817301ee010403c89770a162e946e14977925222f40b980f7008201e403b89771b262e968b4898092ef24a445e817301ee010403c91450fc61f9440f87f113022e946db853112ed2e9603c8ba5086210f48848d7a974b038403b807300560c74825833b05e125de07b804100f201d403491450fc61f9440990a70fe226046b78dc31b76367408d88b70a260d7c4de90c725b216a483849298f7a038c06889490b3e22f40b980f7008201e4070807700ea01a400e802b0a7e14d449491450fc61f9440990a7212a25dc1a49373063a3c6476682e50bf22e947208f0d1eba3ea479f811b116e0d6496c90c7271e051a5d2c04100f201dc03a80690a163c6c7268fc31e96046c64849778f7a03dc03c80e101a201a400e802b1dce0e643b69373063a25dc5d28c5d24463ea42858fc298bb3ecc2858fd0974b0d9c1af8f4c92ef01e403b80751c5a3c4c7798ed11e3a024c1b1855f2161252645e817301ee01044bb894893a71a243e04977a2ca20ba4a4c66b117a05cc07b80df00f201dc03a8029048a076c0f189491b26396c6b781d112ee10f46d88e371b3925de06f81db005201e40b988bd1292396c0e9863503c601e45bc87c0929307740ed807901be00a431f853f0a6a24a44a481d312ee30143e049778a6a18fc03c85091fe61e1460b86830c55252603c8ba50f8124a606881db003a02dc0ee80f70082037c03c807700ea01a401483430692113c0e88e991cd239f474b8e751c42125c88b811b137a1f9245ec07900e605cc07080d116be341449489491a5e25dc65388bd13a634b43448c5d01e203f46228cf70f8247541a3859707513176344866b00e601e45af8c630f81274e335807300f22d7c07f8c631fe522f6039807900ea31fc0b98d05125225dc6538215023605c440b882f10362164818881513a634b407f85d1048a076c0f188bd1889174633885d0917b03fc039807900ea31fc10a811b02e2206c42c903100ee334c0688069003a02dc1938ca119ce317419e85830afe33dc45e83590199) (q (ReplayFast.packedGroup 6 0x5cc02380c7090620e40d080f5277608542e889de916f031c1a48073116d236e039808d116f312427b8c4e8bab189c0e94207818e120c41c81a102e6046c1a4807700e601a445b85d511b6248c10382150a6a318c6688cf518860d6407e81e313321fc42694c638a6a085408d807300d2125402784f118c6032c06084d30fe226046274c638a6a01cc627807700e601a445e8cdc92470d2424180c70baa236c45b8839034205cc08d807700e601a4491855b18c633446528cf51a260d6410a80fd2295318e03984f1196213c40398cff09e201dc0398cdd01fa085408d807300d20d649e8492380e6248a62ec7bd01a2007422793729897085407e887298671e6c4aec7970c1d236e46d809300e614d4491cd2109e234ea46dc08d00e6310c2788c4e91ab023c046809101c2037c0398029005623546198c3b087a0c7422e81d091ab023c0498073125214d464b44d3902a134c3fe45d5818e1752464d0fd109e4b8245fc82f1056205c45484d389a605c245bc0c7090620e41a481730baa01cc45b84d10eda34a403b80790dea10bc039811b00ee01a41cc82e508461b3c4648cdd1a4e331c36e8495009e09c445f90f32701232603984f1124632fa268c1a101c603442cf86890c1a134245bcb6909e22d72268c0e101be0344039802923aa1f041d4845d068e113c0e88c8d11cd081e0398ca509e232c2063c483107206841a484f309fe134445b80c70a7e3b02063c8b7069213fc2418839034201dc75788b7069205cc02084831072046c10384ff034201a46c480ef018e0b947534207916e120c41c834902e6068410384ff1d65081e08d82070fc6204c8fc84ff1d7922de268834909fe13cc0b988b70a7a15044ae48b789a20d2427f84f302e6120c07180e101a201a401588c911b623542cf875b116e14fc29a8c4b0eda303c7da8fbf0f82156c24c86dd06ce1cd41a387090e160c7c7a14c4b8a7e3d7a4aec0f71b72078c74f48b781ee01048ac806909fe046c45b91f9099e134c45e8db491ab085407b8041023619ac341895d13be23542438dc892bb03dc29f9159090e3ef2464c4d1069213fc27981731192120a46ac0f722b1232607b80410bf2046c03b88c911aa14c46cb8f21129326048d0855b09321fbc43d93cb0a3524162b1855b1e45235603b8f10919301dc29f8f1089a30d240b98041090620e40d088c909a203dc46a8905228a13e427980771e1e046c07180df0fc6204c43d8487116e3c9426784d30a7219a478f86110a35241648280f709fe13e42798041023601a47dc8eeb228a09c43f187e5102614e445b8fd3099e024c3e9490580d2236c27c84ff05ca3d9a46dc21501ee046c10383590fc61f9c40990a7116e1354269922491ab13e427f88db1b8a13fc27c80771e4e0a3c07b804111a9236e07b84ff09f2010408d807700d2236c79380c71dd5236e07b84f900ee36546c691170fc6204c8fc8db291ab45140f18041023601a43f187e51026425481a814507d60f32063c08d018d134627c84ff1d95031e13880c7222e133c95640c784e2023407791170fc6204c85392df02e2134406382c4919319ac27984f909fe06844648f671f7213e427f80d100ee00747938ecb11aa076c0f18dc50a7202dc1728fd3067a3bac049855b19223d3a46ac21501ee01044d048c981f213fc27c8041023601dc8a287e310263c9c8fc8fa4914716ec3ca448386923bb40b98073026e01d424181a68cf7078c0ee8d7e890719ec3438349090620e4451834909fe13f47ed467b869220e433d88a38be63f0233dc34918ae120c27e817309f204dc03a8073034e08d433d44838692120c2f68fc11071120e0b9813700ea01cc0d383491dda01cc5b2807719b220e40b988a30906346c3e083ed082a107c12d8643125a23240a08904914701cc1a480df01a205cc451826d12922354625808d008e076c11a8b6500ee336408d80e100d200ac46d8d43203e18443e081f308ba114464c831d04364dd46768823215609dc40b87d9099e05c246dc173008e046c1a485f3090e257440a87f1014203cc23f48d580e614fc66248a38236037c03980290cd61a1c6a182230ac217cc243881d04ba228c46a86550c22074c64c81e10c26312c29a8d38907301cc41c88db2786342246dc07310720d249f7817300e601d441c8c7902360d2429f8c3f008e14c4683855b0932317440a88da98bb023403b8073199a0384034802b10fa1fc43e989bd0a3a09c4671870919760c7c1938339014603cc67848db907201cc0b98077199a01d463c811b23f2340245ec047011a046c10a898101e21fcc3f788170faa22a415f816e90730d2403c84f909fe22f40778f191f1a14fc6d7429b90720a6a45ec173008245141a484ff09f205cc02080e100f201dc03a806900561f8c3f2887b0fe23c647848e3d1f1a046c298853f1f1236bc2ad84990a3a028c4de8709064e0c7c79b4487844617cc0b8434980f222f42438f1911b622f40b98079090e2fcc1a4804101be00a47c085111ef61a2c29e853f1b4e03bc8a287e50fe202840ed81e1202e3a1c9a481d091b722f403c8f53090f0d2445e817300f2121c62e8dc718ba05cc45e8c63023601e403b88db0a263c6c10387e3102647e47d14c6380f201d47084c5d83420d2262ac32f013d26c61c0847e91b703e403c807700ea) (ReplayFast.packedGroup 6 0x4148b649198f221bda486c0f90fa1241684d807e91f30ee4226844289b7125426d48dfa36606ba46dc32910a523662b983730e361d623e8d20b0fa1235613b9366917f01840b5467b8cf6361c72f48b78c7a1762455c7030e022cf241cc4f912ed209e41390429067209c6a088ab1a89209e7a48df68e6b1bf43818b0089a300fc26846898266209a33fc27106ca0b0a2fac5b10c59174611792848b5f1abc01d4537892e146a269c28320a91346077916a884f109c83644cf8d6214a438f44838c823fea1f5c27b05ad0f66189834a8693096c22b848a857f0cf4103c05f016d05ce047811f0436428a09fc3ad0efd01a636e937e803701d41a4801b00d204fc27e84ff1ca104fe03a8073190a13ec644406980ea01cc00d8839069201a409f81a118dd04fe27f80750342389a034c06900360d2409f84f309f213fc1ec87c100ea05cc29e8e4482e701d4727413f82e6006c03a8073040e30c40f1823500d204fc1a4813704f2236464182bf0a7a316a15fc07300ea2d343e042798c8e083a103c073003601d41a4827900e601d429f8c5a80d3006c1a4807500e601a42798c5280d320e40d0807500e6006c1a4817301c201dc034802b057e31cc637820718fa0fac641853f0a6230c4640804703c6156c24c89810fde207c43d851b0a3a1844384899318da047410985af036e0d7c218832518e90fae00d93bc857f01d427c84ff057e393a1dac1e318a90afe27f8075034214dc71380750a7e13fc02080f7174a35c209fc01b069205cc09f83b5057d0f6603a8dad17310ed627f86830d1601d41da83d90432394a1ecc0751c4d0ed627f868b00ea389c27f84f300ea0ed472280750a7e35c21dac0f7008219ac0f189a0857f04fc341868b00ea01cc00d834902e62d346378c8707b2274c1da88d5057e30c21dac56100ea01cc29f892918fa14d46368495190204740ee86130a3642840dc42bf80ea01cc00d813f0d161a0c64383d918de1a243358173008e03c40f18c89057e0c9c90042bf80e6006c03a807718e60d2436b8561169a20e407080d1057e31c413893c5211a31dc1b391d507521db464542bf80e6006c03a807718e60d2436b8561107201a41728c770cfe0d649c585f1019a42cc1da8831048e11dc1f9413f80ea01cc00d813f04f34ef4641420781c201d4039802b012202340478c75186231b41a1843d063904fe1a4801b00ea13e427f8e4e81c7190c2ee40c78b421712061c04713bd007641e82c480370d240b988390906031c10388b7003a13dc03b807319ba05cc1a488390906031c10388b7003a06849dd82070906038c0b983491072031c45b801d0af618fc2a5860d0cd636b403989a509aa17d42f7801b018604fc049808f192e24a43e0413f81fe08542aa811b00d242d41f5938b04f21dfa061c173069220e424180c7040e22dc00e80ff042a13dc2aa811b00d2030c04988bf216a09241f68478818701cc69d401b869205cc08d84831072031c10388b7003a038c3068609134a133c07f82150cd601a4061835906ce134440e8833206a091415f801b027e04f4211890c89a30d2407f866b09ee155444787670b1d038e1a481731072120c0638207116e00740d093bb069205cc41c8483018e081c45b801d0ba2315a00ec1a1023601cc034802d003a134426586090c16236c46f87351a6e32ac049849901c602fc07e8cfb05ca350466186d7009a09c48f940e3842a156c049811b00e6038c67d82e51a82330c36b8271211a0d9468c40e3842a12642ad809301c6037c039806906b2312c26985f310fa23e469f473583421344016801d0996182430588db11be046c07180df00e601a429f8c47186a024c2ad84990e6a085461e80fd06b2312c26985f310fa313447cd1ef0a35237e03b807319ae14fc61c48db803a00b426585bd023601dc039804711b631a464e48db813a038c068807300d225846558ca90b3e156c46d88df193e4b544cc82211945237e03c807700e61db465886f527d5236e1ac8367193e1db465944d1834201dc039806911b6134466b89611955134646d8dad096206842fc807900ee01cc034853d09862524268876d0b2e1f0437a88df12c232c436b867d1371237e03b80790dea011c046811b00e601a464e8cd519ba241466f821503c603c44c084990da6237c3f987ef08ba4e7c22887d510f622a447c8919129a0ec428e836925c9252602385f9023601dc0398c43193a3354078894898870274039806912c2327c65492d506b2156c4cc8223195e1a0c9ea499980d22584046811b00e642d41f68ca292c3011c046811b042a03c4621898091b7068408d80e301be01dc039806911b614fc6238c351872024c2ad8499042a1cd461e80fd06b2312c26985f310fa313428d89238d0647ba39ac4990ab614f403980770a7e30e40d08c351b5a038403c802b09a24754627875b0eda165c3e086d718a21bd44dc83670e6a258411f87090e16237c61d84510649236e0d080731956312446d8cfb0a8606840398cab042a01dc66b8dad01c200ac3e0834718ba0c746758e371a31236e10a80731a6e156c049807719ae046c03480fd06b242d41f68d18916f120c1038531018e20e40d0817302360d2403b807300d214e446d88b71246335c655821503c603c44cc8c438fe61fc440b84d302e2032c26788bc9247))) (q (ReplayFast.packedGroup 6 0x35262dc81cf0c592aa69878aa88c4332ac3e4862119871e346294cb38af61dda53bc28f0d8d296e52d85c894a7294c59a4989877e4aa219dc33b089e330c29d8988937326e43e4498f8e52423a48ac39f122a0a941a5498987320d3a4a3c09d03d124561cf803b01660d3a19dcdbb14ee0cec6db89148677245431c833b14ee32cc3cc82f9206e023c4898989123a48f44a34989811e48f4467491d811e02344ea4913918e244c9188908922b0cec48e808f011a0be428b8915245626244ea88dc923b023c046891d11c627544c74cb39966352248ad22b122937fe32190369bfb035c2974dfb88320bba6fcc23f1b1937de29785670a9d37d63818b029bcb127c6f24df38c8613149294df18c1617626f7c6090bad37ae304868e9bd347dc3474de7803625f26f2c60b0bad35ee321879b245d32ee0e7830f089e16c43218cbb007602bc262854f0bba04546bd4de1826e40fa6e2cdc5151137361d683d09b9715ec3b54dc985a610026e3c23508f537169158a849b8709340754dbf895a14ba6ddc45d0c8e32aa19dc33b14ee36ea6dec141207d36ee3e58db38ae60dcc6d94db98f5a1bea6dbcd21064a03a42978d29895a34a269bc36b1a6d34861458d209b6b1ca44414db3864a00e42974db18bfa2c9a6d6c5c51b3b12c43644d9788063656116812b03a5364e089859e9b1b192c33b4d29893e1b2253bca771a51362e9878aae9b131a6409f4d878b4a33b20f6c23f03d9361634c86fd0d8135fe2d28d438d3229fe1d6910690670b5c1794827904e20ca53bc39914ed29e611f867694e729e453f8fe514e529f6080912c94ef113c3bb8533195529be53b8a7d1fca29ba19dc33b0136149c2918639016a35fc6c2845d041a082c31685b91b0e0d4c13e80611a85361e6c38111049a1fea6c2cd7f0a46149c0e281c11b09237e46f81ac9b0b02d422e8d851b120d4a6c2c09b1b0936266c383970ff5361e01580e10649361613e82ab1a8535fe31c81c71ffe18b26bdc06106a535c62ff90709adf135436f4d4b8966413a19dc33b1a9318e46a3c9cb0c59350e19280e1007534fe2fd8cec9a77050426a8e089a73165c3bb4d2184fa1b2a683c6010bf62bc2681caab144233fe0a0930e99db05042e34cdd898e334e15b86cc867732cc19d4cc58ef60f3a3bcc7790b8932ce6628cb2997f289c0a08b1a9967340c31c852301361f2c69483730b2e0c94348802b184f089c0754b7f898e153a562c28f07a50cee19d8639198a33b45624ac782820f3a562c51705f206c465f8ac5247a2b1a562d22b247a2b12583c6970e292af60a083d2957710541ff4ab3855a1b3a54cc6011421294e3008afc949f12cc9614a018bf206a24b7c01b12dd27d6381934093db08fc45ec5830cf918a611f81e6867732cc31481b10c72148c17c8517198a341c66e8531067627b43c087890f82115419f86cd1a0229b445e87af13ea48ac55d8cd3153127d655e8cd3153527be2ff8b0693db340c2cf8b7f0b3e0e641a9827d1a7122f691e8ab2867733146988d031a0e3374298857b19fe148c65981b10c72149c17c83270b3e22f43c084e30f82115419d8cd113da340467d860f13de348491e8a0293e7168c09f49ef940205046ef8de71c2a37ec6f88e09047a08e403783650ac242224f6c9ed19f60a1c3d78a4f14a619f24f6c7ab0f52293c613867d047e27dc4f789f313da32c44fa4c278c0217ec52f48bd9a06167c6838cff240a18a46858cd11a7e33ec45e8b7f8f7a34ea45ecd310f82138c3078c0b17262dfc60b8bd1184e2e745da8071092a158445e4a01a47a280269fc7970f8234ee971833b1a730c9469bc3730ee1342e1ce8d0a9a630a0c1b883249a531f2c3e487ad11b134860a0823f1bbd34661ca8d0b88aa43b2683c02300420c9407281d09a0703540698325006a074266ec63919ba33b63cc87c1067e33b2680c7a70f9133fe092816a99f718042fd8af299eb05042e54ceda4ee1f2266eccb30c72153c29384ca99a711848744cd1844e09b2663c3990eed331631c8cc3889e32aa659c639196532fe53e922b14fd32ee18581cd01d532ce1a18caa94b71df41e74a5986e61f2a52bc60114cd294e11f89f8949f296c5298a5714b2293c658c3b3195f168c6cc4cab8f8232a63c087c8994f03ec9be4ca58c824d6a3fbc35b0fed328e118817c994308748524c9f81f6467264cc21d1fed2536027894c876b03f41da40c381e2030a64bcedb1b15324603792d6991b088c90c4c8b86c238fa644c3651ed925263c88948907315ec41c4c87823a340a62cc04918b126f603789bc98c313fc63047df8fbe3b32642c21f26dd320e31c9336990303d40504c7f808e485a63ec0f523a50c161b0830498f303f48884c778ab6449263ac225223931c61b190de98df00fc88249998c6e266229bc5530a6d31b611785d498d3116c94742bf820e0afa4c0c0471301318e32393d298bb114c9454c5b8dfa4a5262ac22b238122c607788b098a7112c2214689845e1a22628c1592675313e1179202989b1c6482c4c4986e23fd2623c05d0575310e18f837306d61dd261ac6dd0fa130c6047809124792e962bc837301d5277e0ad85dc93731e3422049a184d21a3a4ccc1c70be9264e3d687c692c30efc200494d8b8605223ffc7ff0006004c90449498886112422790589253) (q (ReplayFast.packedGroup 6 0x33ec7c24f9f9ec211027c4cf89161d03860708f689f3b025c2214f8995f617f45904f85961217fc5764f7f8c164d2a71bc5710ae638da7bcc69d0e561c427bac701150d0386070831e9ee7110c22280991ec13dc604b809908893db62bc901c9ed311447b0803b1ecf070c2214f638f161f1a7b0c3c5078e00ea7afc097012a08327aec6a905193d4e2288a73877e1ebc53984409e87111422180990f1a3d0a661ccc30f913d3e2c18fea9bef37dc2a64f498212167a7a1d05f088a3cfe1b987c69e5315e43e34f27888231343ca4f25828e425c1224f238f321f02768c6451da13c862ff86769cc716843be8e629c731ec471c4f1f8f1617343d94b1196220f3278ec5a10bad2b1609b8ac49e331bdc3798f178aee138a78ac79926e1398e73185dc9e2706c430e4f11813a0cca787c4c326693b463058ed09e1b0e0474b4eed846a0822775c2f9253d3ba6690831e9dcf0e047434ee587021da2761c6a30d993a9e19783d29bcb130c7534aa9a1922aba539c4d321dd258e02d80b6922b0a3c19b433b8676258c76189150a2e29cc554891506763b0c6f2934726722c9c5988b3f16862abc2d38ee38f4a3622768c15b0bbd2aa67618aa89d9b182c9484ec39a023b0a765c1370c1649ca761c33b0c6e24543cd93390f9248bc7658ec315113b2e3c48ec589861b22761cb3f1d83292c75fce2d155d380e1c882ec9bcb190c701852f0956379248acd0112293af614a92c2922b0cec48a89638c7a258a75dc78d23bd263e17086f4922b263c540891514f6145c7f28a74931f245419d8e9d0f364dc4321922f1552145c9a39339131e28845238b3515be2cf4555823f0d3a1c5423f832921913ade5508eb59c5a290a759c7b10d5e1e52757c05b020e02da4efc64513bd3aae26984409d4f1aa43644e9d8f36190c9a44e9b8a1a141c27d8faa96271e442204915867618dc48a879b269129ae258933e933304dc9874915867616c431b862d0a46149c5358d49013626646f389149333130c99a89990a2e3a745898e9b14453a7626193351d362b82589c637098616c42ee8b13026e18b40d885170c524cd459b8e9b8d3a262c3874cbb8d520a843654915839a113c65d89149627165c348908320312a6e35482a50d9529ae74e8517268e1f2c59e8729265d28f620c8d28943b383c23c49f78c6e16c4310c065095b01842ee433b8c422aa450e89f714d618845898e9b067628f414a8e030a5e12ac2568a9a9d3728744fb8b1895372a6c3cb83bf0f561e52722c78d0ded27de3108aa9143a27da70ac3bf089135fe1bc8e44954f169c5844a1d8c422aa46808621268e4ce450e8a89167e2d0c5578d7f166128763108a1d0b2e18fc19d8e1495071694537c5a31639287650e86211551287699c93470a2e29bc3cb87a726e21f143948a83211e28740a0870f261e1a745534a838f4e1f1439493470a2e2a0a537ca6f0c420cec7019339268e145c29780390f961ca43a5831f1d4e423c74d8a1c9d4f11444dc4a6f8c4229bc74ec517131f263c3e54e438c8e41f2537c51714dd38be12e933c8d731ae43bf4e258966171270ac6911c0214bc7118025020a24a49b9936b1b8b1e1c2214d8b80ca132a6a3c601279534a61698e1496230eac2204aa99a5229c6701852e94d30a545274a658a661dba516c1d3006a0c7a50fc295260d27a608280b6931b1e043c186f092df18fc721492d8f1a1e4437846218a4e148c31c8d490f961d2c31089e913fa263499c892d013625bc7098e98925b026c4968dc4931b18e44fe86210f961d2c291809b13ee26346e249f78f961ca49a3851713ed27f60e68d4693ef423c9978b1093d318843e58729268e145c535932f14d1188631c8e250c4227a471789f71a0228924fbd3391a0205046c549e993d218e43e587291c4a4d1c28b89f71a024cbc51149f78f961ca499c93470a2e34040a0930f0e1e1a7455649e9a68e1f2c39485170e1e1a5c34e8a7114ca367482746218c72389499c833b0c4228b44fb89e9143e38b44fe4a2d8c721f2c3948e250a2e4d1c8478a1da65e2872310c33b0c42145c74e9339155205045164e9f8bf24d2a554c14126722aa274ec7cb0e524ce4680908f1d3705049878aaa8c431884717cd0115113716075859b1b8918869a385170c421e9c3e28729150537161d287769507423c54146218c424d1c28b8dc50b2e145c7178a849b8b29745148dc514ce2a1437f8a869b8b2a045428a871b8a08fc94a832908fd3a5e23f8e97066d3a6636786cb098e495a74bc1e307a52a6e8648a9a9d130e8c2444e87847e11fa713ce27219139d68278a149cd323d48364e5f8f621012729c28f0d95031e25880c69c131a8c3d88e089ca3046c6254e2588a2071c7124e2f8d3638bc3874a2d9c9e4c3c5164e4f852a2af2724c5970d21391e94c8b229c8b08d423f4e438b2e1a32720c6ff268138fe1d291509c730b4c8774e378f4e1f1271ac295079938ce2df83ce9c5f1ca43b7462188961882541ca83150a1a743d387c50e521c3a716c295219138a625593689c4f0a3c9f44e258c5a38863c287c09c3f15cc0754e1b88963f6270ac7b112c134de69b831e9c270eb46dd4e1186f21dc2707c3790695382e9878aa49c130b4c37b4e078282296a702c37908f9380e2b38e018ae61dba6ddc28f079936de2b385730ee5) (ReplayFast.packedGroup 6 0x1cf439049319e5624c47694c97992e3cb46cd832f1da94d9e04d936694b3071452c538b86d60c827aac36b06de1c8276fc36b063936ae76f8dab065e3d529bfc0650d9132060258c80a6e709f4191536f87720f7a9b5c2ff06614da617f923ca6cf127c01d535f823605c29adc39d06a52a265448a28a44b1e4c3c89224a68f10040c78408a67707c40fa81ae94df2a9c5375337954e29bc58541c1838218b299ac36d0de54cbe020807e9947328c0d24a8994aa0bfc544530d89ee144468253018d961e441ee415182a200ea97dc3bb077a00ea7a8c3c11ea14b8651d8a450c0228fa7d3c23103593d461e1803a9d4b3d447d384331d4906f60de814b049a081296fc6451fda00ec0a985d8a5b719043e052d7841e08341269080a5ab02d499152d382b20f92956c79308013ea67d48a9ca54f2b5456b860115b94a3e7f48abea4132b0c7f48aa08fff01c43ff51f3824e04a43ca510d82661e527ffc3c30801370e12c8dc29d7f082c0ca820c9d7b191c2a64e9f8c7618aa64cc2771931329612880eb0156329252cc5b90c5923fe189845d016a0ab41a840e1805a17e447f80e08a43148481048ff88a20efc7ce86bd253e220c8d783732411148671185212051038601685f90d7a190452c8e9f11fe240c75e80e1221a1e4c2eb4ebd947e29042fe8a3a94b33ffc0168e9f1d7e1af4320845114b229a63c387c094b31af42fc8ebd251e379c8f984511f3a45848d78443233629a40d88a59154e4bfa947d28f0d793af635e864101c21e4c2eb8de7096244344ed8ebd124d3a7e74f802ca51f17e43209254a517071c31852778ec21f7292bca49052a2a1a92ac25d0d2900b635e8641005a1e6c22887c081c31af432084511f3a46bc2209209062a0dcc3e3878b0bae37cc25e80e0a4134824320919b24a71a3434a866104a148962578f60a4331274273521795161c0c533520b8dfe2d12904c02b063d480e3c991d4a4030974324933c9d6f3f441ee47b381ee01fa016c02d0f663ada8f9ca3f23e629b275bc3bf07721e341d5879324021af422891d51e861f2432481b11d6e2a9c30c520194da2a2453a8a510d364e9a8f9ce2d153944ee34d913aa3ab197c92c47b38d7a1e343d94d6f8e5635ba3d9c60d0f65474e5268295151529a65218a7b14d22bda8e0c87d111146be22881bf088544063a587c69f6b1bfc99f49bb8c8226ec3e2402da20200b27b3c69b027d296652c8440805b00b47b391610d7a11448d78b0b14862c7414a85a30b8e3adc12e8137253e3ed490751af8d7a4686306934a9ecf3d9c880c78126e13d9e8d0802d805a2a9c88081b1248e1862016d1610d7a3d9c2288f9d0f2e00b2553c5a5154d46868b086bd1ece11447ce8fff14f61e5c3d3802d888600b479387c6a33b0c7c22045478dfa1cac539402d837e11443c585bb005a44f425585471e7f3cfc22045478c82466c2a381f1015a4cf433080eaa33716642c980eaa21b1e4c88651838d3a1c428b9c527007545b69cc8a888b5f1ab42d7516b852a1b0a759ceb300753c762588f1ca2d312f42ee51659da243fa8acc41905e5454614a83d3079a04dc3bd91250bb91af635e8fd58f364dc27e8c29f055e00ea7a9c5170c2d3bb621492548d7b1af49cc8f1508a22cd47a181b1038e2cb487f8b229d8343d42c54ebf9d7e2a22554c87b0fdd29ce98387670652442a52bc6491fa123261ab88c8927f1ca438846bd9ffe1af49cc8b0f2732114459c8b21150224fc5398aa4927f168c34d913e8d7b45647ff939908a224fc52b86bd0bf62c9c52082952586170c1e946bda732114452b8f531d6e3b049e5869b0d7a2aa2760ceb70b4a171c09b8ec1219244fc14a8a409d832a7c8a8864b0362191c776867694af29d453d8a570c9619dc9629299046a06c43238fd4927f45647ff939908a2071c7ec91651d824e647ff915922ca11440e38fd90d3624fc14a911194824ea4517493fa73211440e38fd90c7643244a1893f22c21e4c8888630a2cb11440e38fd914a229d454487a50b461a6c3bf83ab22c145667ff939922b145860e39100a2b311445848a3f14da0a548ac81b1038e43fc58551599fb2432454e5151953e43fc550514b8ad619a28a3c4b10d2e1b12755c3bf1d5625827b3c4511ecd02c60588278a22318ec0e384510a4e44447b0513f875a44ea78fc29518b53b460d882088bef192c2fb4df18c8a3b4478f8df0a26f12c42a6512589621b126f8c15b1be1447634d877ea223055c058820ca21b37cc25e8f60a2171a6c3885105a0c215e4680510188a2110a86fc5710cd1431e2b98e290a5d431603c9172a16300e42dd50a58dfe4a52850c645038e4c02841c3ad0b4e44ea83ec425119941de8f484eaa0b313547e550558562108c81750438af219a281ac4211199405e20683de9fff0ee47fdc42318d127ce34e87a313e53fde3c6906c9feb1cac7eec3810ecd3f6e7298fde9fab04dc1044fd38af6192433a4fd18e521f12719ce331b313f3e7ec81b10c323f3632493388fb304743ec434988520d223ecc1b721561f627e1c7490cd13f0602c82f09f7f1e6435192a69f7b0acc3674fb585f2027419a4fb3897e1b325bfc64701622dfa7d7c647004a02c42638df69f532a943008a949f4b299c540860114d93e262b585230a893e1604a809b019e037497d4cfb9f12))))) (q (q (q (ReplayFast.packedGroup 6 0x4d7aa71c74d0f8d506e07d941aa9c31e5c3cd879d15da299ca6dc141142125c6a6b94db0f0225c43e487c70cc6399c4d754df8e8e2fe2a6eca1b02822c3aa6dc5f929ae1eeca6cc59d298d535e3cb879b19f5294e3ce87970f363e943cc92e1052a294c58a54d580b2458aa69c7990f36458aa68c7990f2e1e6c58a8b1b0e062bb2a67c7990f2e1e6ca66cb1516361bf458b54cb851e4392a4eca230dfa289a3a3c1370f2e1e6c3ce8a75161205043a38a14a45b0e443a587708e8f1e5c4d28799164626a42fc87bb0f061e043cd8cfb15e6097437f87030d1e1a54a4e8b25165208bc91682d10e8e1bcaa64d3f90edd531e1338694a7ff1aac3904e3d9e1238f41f68f6e998708ac1138cc2a20b4414680906108964ffa793c43f189e3c9a9ffd3ff27e5531635594c38e9a1c82707c4611fd211e417c8e0ea9831ca488540ab81560d4aa5fc379283d47ae3cd845d23d552f617f8fdea97712ac311852ea9731d3435587ad0de537261db8dc88ba33a4c2e8862aa96f1ca43b254b58e9a1bc2a59c74d110538661568e18a9630ab436554af8c86130c2eb53f98af24fe2a56c22f088535be3808d6e848f19c412354ab80d603e41ab80cca16f11dc1ad90b6805700e4018802b004611447cf511ba236445aa54d45b1106123c13289aea94f1e6c31b87c0a93718242ef4f2582360854792537b892e14749bd84b89caf018c2eb473d8d561cf26bbd49b1cae35daa52c125025218b2a51c6450bb9476620691d8a943165c8f2549f81320dcc089549d8f7a1eec104549b83c635daa4ccf6b0dae3beaa4bc79d0f2952561b282c6a55b1e2c95654938dae51baa48c71b063d30d62b18c34a91f03bc03f548d842e03fc402548b8eb215e43e44ddf86e60c926eec56909d1375e32185de9b0336046b04dd59ace375c0ef8dde9b0337740ef8dd49aef36040ee8d769caf078472b51ab9392240c14a8926849703c40f189812356092aa44c2471062215aa43c11f02e152162ad88a8a907047c0dc5481a5c60c72a3fc47500f951f630881d2a237446c1c2547b8bda180aa3cc4990ab613626bac63d1ae951de11781d09aeb182434a48498122023c6ba435f84e60ca4424401d86be0072423cd591aa6211c6ab50f7842a43dc0b7547586ae0e22a39c1df00920282a38c86d0ff1463e07f918ea8df489c26c946d8026006484651b789ea46da4dec5650e7500764de801ca467115491947d5902e1f542d4935ea8d714ac74954698c6a197c31653b182c20f92776c0f9276201fa12dc25b08ae3bb2a33c5530b19519603282baa00f108c8035463a5f600ec0a683de8f5711341f1441188221eac836546185624fa2878c40f0f5e0edc229945521e2100a803c2b11976401c36583e10946018c0a6803aa543059c950545f85f21c8a9d3c79d274d195632a81b910422272a2ec2d30f621aac379545b84a6123aa29c45328a5516622982b128a5515e2258445091a089c08950ed874643b2a2ac40b20dd514e20591d8a83f1a6ca0f86c2a8a311541ce848ca89f01949b3544d8c2639c28dec6dd0daa3e02486c3591219101e18c830b0d790c168de84070609512e24c855b00e2024c10d88050ffa221486887f10a3643f40da80a4a10b01ac84253c3808204740ee80f703724f0c03f5449844617a49af54478ac24e0aa22c5550bda4e0aa21c815212a0522a20c09906e203aaa1fc55b0932135aa1ec11d042606e2a1dc321063a0a2c38f5439825631b2404c041101146061119180a86f1a9439054358e7e1dc2a19c73f0e4117d631b85f4a84b01d40399424a8630aec178542f81f201faa16c46308f150ae355894ea8531e348b05427851e0bc2860c56304e24302470c64511c1509612d815b0349508e0da90fe92e3006c4b850dd81ee090c86e807ea84313cc7dc541fa2160a3c17c834aa7db1cfc92e5245889e491280bc459076e405a879c27121e619fa1dac0470769322e10e8c8a9d7b02d475e52d388b64b4a945c63b251536ce38d8db287b3113c1ec4c5981e6316263fc0f118fd296631d8a58a6df11349b7527f8c6e49fa85ac06d2169484610b9210a0830c04820504b80da4fb219fc33f20964dcc15d837324b9430636e90c100d1507610a935ea8371414022807ea833015c83554179e561af2753cea708fd4fd631a93f4873712341cd8f42a8230ab49f4528d88b24a32a07d411281d50563d687570f8d504e2d3934ca82310bc557540fa5362abaa06c4590f81502e0be83bd07bd502633186908227044c87354078f8e0dcc79f84450262074aa02c267135d500e30488b688fb0e0423e49af8e9226baa00c5230c554ffe24493f986de4b3a4d0c60913414fd632f8690a7e7112c24546fb8e42312437d53f1812a026c2a653ef812e026c3184cf98fbe33e29f5c46108f14f9e3c5878d02693ef62638fbca7cb1ec41698f18a7b31a9c26086c8a7534ea456b47f781e61fda9e9c3ff05b21b2c9e8c7910f12100a9e6c2cb05194f1e0d0819f05e54f0e41087e48dd71bac3ca53c188ae098c90753bd8336066417a4a6f94de17129ddc7b10ded4ed61e19080a757056c12e86090d1e081434485d8a7532b542fe8ad8a74f0edc95453a38e863d543b9539f8e861c829cacee11b5e0cb479b538d8b4629d2795c45125b53b5619484789da713042d985dc8e7b) (q (ReplayFast.packedGroup 6 0x130c4e0897f1a8e265a32dc09b013233a4170865a92a3109422f4917a77e275c4f1870112fd23ee04c8097077e40f2479cef10dae3cca476c3031c12009a181c027060623b49f482d9191d23b6181802719a6036c04a809900620b5c48b8c3f139e31ec62082e511f630dc49c8951065a23b44778ccb11e5254666086d7196924e667386d7199123ee04c8951127225944e688fb05fe11846724c7b804e0c0c4e789170132025c66a84490f1a1e447344c41804e0c0c48b80db00620b5c46689d7199a1b5c6824c3f804e0c0c66980dd01b652c41cc87890eb21f1a48bc2e705d6245c36587910f1230fc83680db00620b5c4a1896d12ae275c2309498987f026404b8448987b3b1c6d34c399cb6360261bcc450dae30e24e1c3ad1b760bc24cfc095013232dc4cf8c37065230f24cfc32b065a32e2181c02719a6026c04a8099012e325c4e193991286276c4b68cd5133e4bc44ab8c9d08c2324c6728c411a2e33cc63d830105fe0c0c079944a933f334c04a8099123e267c48193e905b6338c61f832b19e13356013896d1286036c04c8031012e275c16b8ccb12ae338422489270f22333e70986ca9997327423086d7199d327604c809719ce34d464a49c392e6270a64bc09501321f4c21c8455069d270e06d803113860b5c16e93e89387273c4a189c313ae323e35187ad0ded270e4b68099012e323c4e1846112ae11243c886ca991f0a3c15890c9124d31ce04a80992625273e2148916804f273c01349c3812a0264a4c82e91385273e4b989c929f2275c4bf8703050e278a4e1c34d192e240a48cc78d1231267e37a8099012e11244a48e4492e74d2c0d188cc9263354c35f8d5e913b0b74498465b813602647a286d71de9109604c80971c29009e01384250cb64efca7d473b8132339232dd3bf13ad009e212802701b600c416b809b0132196c44e8cc919aa53dc66f855b09321b4c1b1873b1386273445691c72196273c38184d88cb7196c44ec6d71139196e32d889da732275a32dc02f01b2036c01882d70cb605f4639465b81b600c416b809b19aa12642ad80951872025c6478099199201c406e80d90116047c10d865b19b6333c1b08433113a17b466c89730cd218440dd882921562214066851f01e603d43848ccb240e335a4b9c6830d0a335c64e80f503be328244ec9730dfe267a32dc097191e086c04d8cd50932156c2f986130cb62274a7ec87d0a3553de664870b19bd52d60ef8244a607174c265526f8132338a65ec7b11a55245e3e9923308711f4e04c80971215109636880270132025c3d68cf7050e10949cc89c913b6278c3818cbd1a561f4c919890b08711f4e4e483cb12da245c48f87d29a570b4c37b8791080132f667b89db13920f2c14386d1085225b448b891f08321f4e4ab8071013602540458099012e250c97884611882345c6498c7b19ca156c24c811f0606136443887d300960124961491f8132025c2278444922f25b44f180db019e007c01883a912060aec8d583811971242e2258444884b0a1c3d68cbd119a109448b891f0e06242a65ec0971392276c49388f9197a4c0c20e8dc9087132f64f187030da225b465e840d1a5532f604b88f912ae01c404d8095011602644a192f108c2310468b8c9318f633942ad8499023e0bfc18184d9120621c415487d3009232f2695c3b701b6033c169928d07520bd2670c099012e11349374cb7987632dc1978ce099ef1eb435594b4804f53dc9cc8cf70f7e009a67bc097192a02646738b5f01b6033c3d68d2b0e8a34544f1843312ae4d24917896d0752240c1c08cf69a6b10cc68a4027812e325404c8ce7004e00cc00f8d151ee610cc4ab4d2b8132339c04d8d2b1a6a1bc438586ab13b553dea7b939929f72724a7cc6ff12fd53de4eb842f1a0953d685d91e10a950f2601c8037079145ce2d885dd02be056c2e8814f22e537ee16983991bf553ce15492d29357190c26189ab24c153c601b85b729df3a4ca3b862aa9db113ca76830f1f3d53b601d81cf1ee51976291865d0c55334e04c809b234513262648cd2854b1aa41529260a9d710fc3ca54df88b20aa41a54e5196d239446115103867a20ea458d103116125c627c850512e1452627c8bc0a007149438f497192e2306a728c4f918353066313901c976303ec07c8be895cf1dec1e64a5f8106282e8a4943e92e3303c03294d28e8f1d1c505808712e2534c3cd87990996127c5fc82eb033a0b8c0c58c1b18422fb45db8bd3173e024c2ad83591ca125c650589710e8e17e43dd8a5f29be0bac0ce82e305d2062c6078bed176e2f4c5e38b9f09de14041ac8271283a306c611881b2006424434782c50da24692505d4ed29be282c3a38ae7173714246074ae7a9da537c5058a5f8e8e1e5c3cd8c0f0b862bb2505c97129d612c452f8ae7030e404c8ca94ef14161f8c27e88131736512460c4ae78a7e12c457384fd232a53bc5d78b790fca2dee3f8898095cf14fc29880830fc61f9443787f1232a2b9c4c08bb095cf2de4a1f8b7a94bf53c428794f314171e5c3cd879d19f62b9c52f825d0282282aa79c5f90f761e5c3cd869519f553c63a38c22a9df020c8a2850f09fa03bc60a8c050a7e2de2a76c74716d153ae3a3804116d153a6437886497632ebca1f8bb0a76703d49d9943ea9cf1e643cb879d150a050451054e58442) (ReplayFast.packedGroup 6 0x356c69ec18b031e30bc27e8d669a6b01a46b04d278316356a692c477042e522268bc0eb135e477c2b587729a0b0e943bb810f05ed33ce6798d2509f23eda679c4ed09e634f2678c39929bd33be1f582f699d703dc1214ce9889e1102673cad7140e050452e41c18c760702672c6470a89338e6bc8ce31aee3762671c4771aee37b266fc0fb22f2519a66dc5550ce613d42c84cd98cc2477a66bc1fd199133566168c1b0dba2f4a665c0ef25f1332602d816a9983018c0b5473b8e760d4260ec66b0c1d2f5610d9031215620c40b891db03712f3e5e786d50dae30725e7cbd50da62f3a65ed0f50b1932e602f94d2996f394427b851116bd32d624f84ca8e6f0d8c39b4c9d90e6412c64bc01709ad324e12a868e991f08bc30f81d498f704c40e84ae98d7e2ba2639cfd107c1310608f87f30fde1fd440b881f106242a489181b6987f13e42768d269877140c7e24c378072132a4e6c5a725fd25460b38950938706bc8fd81a6933f36ec9f4497788963d0a4b2c1b526d1254622d86451ebd24fe0ac8f5e9273103c931493383320bda48cc2ff0e25245e04d80990e4923eea2a82fc9187025404c8d828cf719ec6ea489d8c86130c9f84863812a02648dd473b803e00c41cc82ba8cb7192c33a44d187661dfa242c78f0e49104617f910a85f7112c7ce417387321dc2013c02701ba00cc271402789a20bec208802709a20bec206817313ae25b4a2c845313921bf474489e2804f134417d81730822275ca7d802709a205cc17d8475082212144e08ce112ae10341db928d120601ec06c80cf01321adc66982b113b60bdc8f382ff06f2245c475826d06661d6c11f886309fe3ac2242c17305f6399c48b42fb89a2338417d907d12ad0bee26882fd05f641f44b642fd99c24c1217dc17301b600c416b84d1012e0bec83e89430766118444e842312861e8c06d84d102e600c416b92f1004e01ec04d809705e6121415889c90d3218544da877f0b423a4a17dc4d102e641f44eb417389a241f436884d119c2009c03d80950132255c32d894302e61bd449682fb0872240c4b684610e76276c17f82fd1b351cee04d809926ed0bf601f80ef0136026479e8e591e750bee04a809905524a3416f834c82e7009c03d84d10cb6338404a80991b064bc44a1895700d6036c067809b012a026404b8439120625b4230874513c60ea41c08e811e5a3d646d18f5b1c620bf417d855b093203bc01f81728cb733844ab840d076e0b4c94693bb05ea0bcc48186ab06f20a3c9b589da89a34e64268865b12da104c65e802727321cec481809909a2196c4b6934f12ae104c03d801f0062275c47d83a305ee0aec669926913b61ca434e88c291f74e644eb873b12060264268865b12da4d3c4ab89e30dfa272466989db11e71a7439588c385fe1c4239dc4d1004e4e6432d896d082601ec04a83952622386417a89e313920b4c37e89d68cb713449cc8927012a0264479865b11f60e6446189568cb71344013807b003e00c432d87b105a64e4c15d91588cb7009c9cc890311e61d6c268809913ae24cc35b8cd312321cec4ed8379084a255c17f865b06661db443184ff0a223d1a499d39911e6007c01889c923560aec49993991206134404c842512ae0bfc76b86d322151cee9cc890308ea134435b879919a6276c48c837905be24e417f895712a21cea49cc8f30eb6009c04c833310c613fc7994863807e1c1ca4788630fd924669cc89d719a6276c34e88f309a210944ab82ff127e1dc2479c47509a2009c9cc807b01ba036c0678099012e278c479890307520e0448c89d70dfa272466989db0eb21cac79882ff1c2a255a48cc01f00621ec41699393286123ce9cc89e309a223cc4e486fd13ae0b4c3d8891921dd23ce15693e9122d23b6147834c89a313440139399139e25b447689e30132025c48f844912061e343e387291dca14444bf44d1a732273c4b688ed13c6250c4ab846109a241d42308927012e23cc49c8e8091e7025404c83811186240a268c0272732273c4b6894312ae118447689e3124e026447588f309a20e04996890289a3025404c8f2d2192368c76d84d091e725b4230907491db4e6449389cf12da23b4479895712860e644818fe905fe276c6698e2d139124e649381b5136a399467f899691e723b47b887bf0136025404c809708921e3414391c70f8e481c2a548ed804e4e64493894300f6036c018828705ae270a461d4cb0699227674786d71ce50c0e27f8976804f0c0c9df80268e770efc7ce465b8e761b543698ef2804f009c32d8c7311da0c0c669809913b6275c481889d1186255c17f841911e5230e2128302913b009c32d8c731206334c4ed8303084a255c17f889d133e0b6c937489d812a0264171889c8e771cec7a6465b91da0c0c0138cd301ba036c04c80970cb6105c70d83a3072a276c4eb89570eb2278c48182ff0e5633bc7a682e10e771b5c77b465b91da0c0c0138cd30132025c9df88c313b6275c4b689170eb60e6448189390d9625943c8844712ae0bfc32d873b05c20bac479473b812a022c04c8c3b19ce1b4c2ad8cef240e33ac39d84f701ea1194231912c9273009c18193bf11da245c1cc890313ae334c4ed809905b20b9c49c82ff084a255a4b2c7bf004e0c0c9df88ed122e1b2c367878f27de25944da4951a82e25424b2c4b11cce))) (q (ReplayFast.packedGroup 6 0xb2233fc0cb1aca15543298d551e62089c1158c2f1a9e35a46ae80fb0be64452065c67f1ab2032c77b8c2e8cff032c61786531aaa039c0698c890b3e19aca848d5d1ab60ba40c58d531a9a0fb433f55099e62354407e8211108220c4124950788ee3572644c75b0ca635540658c2f1ad638246a982711e623544644913590aa401663c8d5c9913194c6aa835901ce20fc16286d10dae13a46b040cb9ad6194c6aa80cb01ee354411482271a9a353c6ae83ed226a322440d9031000e42443f490050da252528a1c76d0b3d032e06586531aaa08448a18d610dae13fca3794fb86ca35728a1d02b1ac6470c6b480cb01ce450c87594baa287024c3298d550fce32446ae50c3a5c60c92065c0c1238635a42ae8d630196142c70d40cb819635b406091c31ad215846b090c32285470e3298d55042208c46a68565a21e3572065c0c10196194c6aa82110aca35a41188d811ab9430e853881f0196194c6aa90c30da24fec16282c71aae09bc00a91c329233534988c3ed1ab9470e10880e701ca08b41188d4f1ad215746b184a50e360c9429784312385430e06086531aaa08446ae90c31ad208c48878d4ca187157485d8d628ca754043298ff181fa03e4758cd511e6230ba329d509042203946ad82e305b630bc6b58d5300d653eca8387eb1ad221646ae835b25b2358c3298d4d0452354423b88db10a6537c6ab83271ada0a0ca4846539ab60b8c6ae835b185e53ec3f588591ad6541c6b487e700d63ac416d8d532a12207c4099311218635b46a882270ca64ac41c28487065235847f88d568ca708441148227226a35346a792b11aba119c2308171011e06ec32990ceaa131f8ca7d94fea9bf0d74a6f54fb9ad6540407380f9242a02146af84ff230e3582758cd771d6140168a2808301f6142c27f8d651abe40146b04eb19aa63ac4a8051358452089ca7d4eb1a89630bc02183e701f2356c1fc8d6b1a9a44d48618eb11a9d53eea7d8d4caa0f08c41158d4d21863542a82c89710e946ee2b1855f2375540e2f984dca9ff512c6175311a8964c440478d4f044e53fc6a85311985e35741b494ff1aa2089c1158d4f1ad21594a8180431aa60b6498880f91ab1540e1158d690aca0da40368211215e03e4a80d4f71ab153fe6b590c3a9ee430aa7dd0a91a9d430ea7d8d6d185e357410880e51ab20d6c88d83e72185446e6178d5d08ee0d6c07b8d771aa6010c88d83270652355c1418ff11fce0c7c6b086d10e3639646b154fb985e03dc6ae94f71ab21d7c63c88551aee1f9ca7cd1171aa553de16f8d5aa18703dc23b90c308e1537e3af8388a623023c1089311222552ee8c38d5ea93342347c7c8a9000e3e3aa44c0fb21094c460219310a8b30d6c1b48d591ada04542b69140a1c7044487154558aa6125c28e4ef585c23bd46ac544b85c6356aa18c50b09d612746af53af886606ea164c22100da0fb49d790cf21b220fc00a82c8a75f003c00893aea7fb0d541b68d551aba09dc1f6936d859220649b64a7d8ec229f29ddc66b04914dde6b190bb1ac14d3e2f98f449e9b088c10c8d4d1aa206147a68c2ea62713fc6b5500b8aae402a988cd5b05b6354a982c70906494bfe7048d52a5f3005c00c817110320b1243bc87510ee40c48488171002a0b12978c073021a03aa955c43103b60742937c21706b622a28bcc09106c2433a4e1c9c323c645e48fdc1871ab5360e06080c90aaa154c2ab85591ac2358c6b48d6d013642ec9fc8d831ab1478e0c78d5a938706340c291e3138635928f1c5550aa646ee6d38d60a2f306bc1fc8d55185e0f9c06085511ace2db40d783fd07ee35744e18d650aaa143c6b0808520ee1f8c36891ba938705e40bd9179021e270a8bcc17b00ea0f9c6b38b6d1a4e30bc0d783f907fa0fdc6aa91791ac2476e8f482b8a377429ca4a51798182032c2a884fd0ab6158c6b18d6d013603ac1b98d5704ee37641615159894a0ae2891cd5b07f2355285cd13d255542766ad83f91a99426610a818d1a9941d627b8d6a9eb735340c68d669eb31b5c6b54f4d9de63564080804300fe1f8c437889f1ada15e42b98d691ac650fc2f985e51a9a06246b34f47808639627a2c17d1a993d0e00a82c29e7b03ec03f4f3b86b63572798c19d1ab53cb66ac8ef785d6356a2c8c1010ec6164277ac7051ad53bce27c84f5185e067c6b3438786520e1a76dc3f91ab53b5e36984990e1631dc85c887f0be617948658d4d1ace4a9427f818d185d3b1e2b894ba9d63089c6a84e8f82f6100a740d02b1ac139ce04893fc9cd30b1c85990a700063e3a72dc6dd0ac6432c41f84d9003201a2722cd670346356a718c10106ce13e461a4e1b8a62357a70cc0271ad5385631390469c130ba46ad4ded800600448f14d838da208ac2ba80790dda35546b58359004e1d5c8aa80eb1aca042c61785111b36360c6b14d9b8126154c0404d839ad635940858c2f0a221bb46aa86d104562db46ae8d831a9a366c1f68d5f292a426490a4d838da2360c1f394951bb3429c8a14dd58aa6369e8158d629b4702146174d9b893e15c42714d8382fa4d8c09686e29b0342746a648ad88a209e2382c76106ba1b4c2aa8705115a1ce2382c7610da613dc4528704913f35641ae810109f230d46aa889f1aef0b6c6ad489f9ab235ac36984f90ec204046a9804300fe1fac44f87049a8f) (q (ReplayFast.packedGroup 6 0x2bba8adcd4f2132445629790f78c7218b284cc06f0e121c6c64ccc991aad26f64de8d690ac22bbe9bc8d60937b2db49bc8d610aaa35944de855b1ac526f62cd909890af225c457812b1a9e08743778d5500de023c097812d0dd62db406688570aaa154c6b08d630dc642ea42bc037025a04bc44b812b1a9e087404786eb0dde355403788af019a00bc01480810aa203ac5778d6910ae210401a8b6d1aca4af48ab8d511ab211dc1c4875b137a35842ad8d6321321b449fd8d570e36263a84cc759211b1c5c63ac7c30f2926f65b689bc95df2db42b08d61137b1b8c9bc48af805200bc04080ed1d6203ac2b68d64912f04ac6a7821d0dde355409686eb023200a40178035010235b457780ed1d6203ac6b285690ad6159c6b08d691ac61b743098c750bca359c44b88af110226f463b8d3d8e12263c6ab48979d6235942b58d690ace358c30980c12156225c0dc8657047a06246a84c75a5ba541463a4aef9ada42640958d4f011e1bac10e86ef1aaa01bc87b880311422bbc6b48d3d0daa35aa69ec6eb137a1c248464aefa1ee00dc8d38d611ab61bbc6aa86dd00de04ac6a7808f0dd6087486787e72196062c69e8aef185d43de2b1855f26ed42663d69098a11b04ac6a7821d0dde355409686eb006a423284cc6d11ada04ac6a7821d0dde3554097812d0dd600d45b687950d5642364c78d571ce600dc76bc5590ac6359415c8d60931f0c949c2831e8ddf3b6c37747d78da635aa377c12f025a00d45b682d70fae3584373c6e70dde1e523ebcb6d025e04b401a82d70dca35b4368812b1a9e1bac266908d289630bc76b87d7043e35a42b8856b1ac635944c7889e9daf158c08c80351d6235942b3856b1ac635a46b584990c2613fc26c8ed710e2355c410887d190a147c21893048faf2db4372944b185e35b42b186d1011e1f5a846cb6d025e04b401a82d70dca35b4014802f010203ac8468c2f1dea043c6b2508d805e00a404080eb01da2db4097812d006a0b5c3728d6d0ac61b440958d4f011e1bac84687d7a6261f5a846c02f00520204075821f042635a46a892bd259e227a7a3cd65021e30bc27f80848dd74454a7b86ea931f358416b82d90da2263c6a98c2f1e8e35aa79dc175206650fa375cf3b1ab11b9637286eaa0974e142698448a0171f143c4871e9eb7088c10c8d4d1e8b47ec6a84ef78432402a722c03501023d143688e45059a3552722ce111d6209bc018808106ce391404880931aae358c1b5827d0ade354c9788c2f058a429c3f191169c8b0d9c2ac8eb104de4232708c2211ab921761b385f30dba4db2238cd51042a0f9c07680cf1ab2020403d81171ab63574a2c847708e221743f382db29f1349e36886ed1166358266dc2d91aa521162a9858a895335541388d6100d221044229091206221e469384a91ad217942f98f5a895312a46b28e451d6235546b0827100d221144478f311aa2336c3ae8d6a9a4f158c1b386dd00de3cc46a884df09ba004c00b8d271ad212a46b28eb109ea200c84c8d669a4f121c6a6818d1ace13ec6b54ad386de439a51cc845214e21e43f184d90012020a498c0910652421a254cf2d1ad624c42b5810f0952359c3418e110b3d24c6039856b021e020401384a91ace1a0c4d7859e8953043c2b584a91ac23cc46a88073010235ac01384fb01d63bdc6ac80fd12620dd41b98d5d1aaa355c10b84770dae4fec420883f1062215412494750cd61d6c2cf49319ad635846b686d31ab201cc0878081004e03ac1aa893128820b741688d57069a354c1948a38926335ac6b08d6d0da6158c7988d511ab203f46aa8e0928de0bbc10a89058316353233fd04b09ad12a66b59197094a12742a484a90ca7349c6a644a9a32e12746af8081094a194c6b3850709523cc46a8816d03520ba4175842912621b346ac950715a5194e2ba86830cd218e42a640cba1222352040c2110ca635540658d651d62020487b8c2f1e62354433f8d69046208bc6a68d5d1a9e4ac41b283ed011e42d42be89048cff032c6b290f7185e3cc46a886710aae3ac43298d5500de084433f8d4d045a35746a78365011e0334418950a8cff032c6b285570cfe35840738d5d23da456a87bc0810196359433f8d6101ce1414a5d40818196359404085531ac619fc7404905a38643da040cd5d0196359475894fb010230bc48295091aa2194c6aa806f04220d94066883122b635341188d690ce2542e12491c388ee3cb28adc6531aaa032c6b28eb1120a08441b2915a920b19fc6b080e70126358c25284e28103032c6b28eb10ca63554040808f0006003c6a7822d1a9a357448291f8810354246a880cb1aca3ac4a7d86531aaa08448e180811ad20d941ac8671010a1fa44188479049154260658d651d6253ec3298d5504223cc41138c2f1a9e3574047836501013ac607d80ff1d6153ee368867f1ac2039c2745115a9f63552577c07f0012136233fc0cb1aca19fc6a682291aa203fc2aa822d1a9e023c10886531aaa01bc6ae83651152221c1188d690ce22bbc61784f90b152bbe33f8d4d031a2bba644c4ed23692bbe0658d650cfe35341148d51046235a43388d670d2613d42f28aee8cff032c6b285550ca63554108867f1aa203fc64485f31ad208bc6ae8d4f25620d941f6808f216932266ae80cb1aca19fc6a8855501fe194c6aa83651eb2) (ReplayFast.packedGroup 6 0x4640978d4d2302207443c88191aaa088c2f986eb05be21746ac84d71fe2004c86c4897903235540978d4d04461b9c6b085f30dd60f9ca7b8d591ab63fc417182db10ba30bc6a9804300fe1fb4642908510f21b44725485d85c635ac27f8c2e903322846ac86e71ac222bc6b686dd103204bc6a6889710b920663738d61025e353408c836b1aae35741f68819230122be4508d59025e353411186e71ac217cc375811906de22bc439861580d2353c01b80350122024c6ab86151ac5248e36e811291433fc442ec12f1a9a088c3738d610be61bac41ecf59022518562b9871b064a073c2974113a44e51b426f40698c2a01a46b681131aaa04bc6a6821b011e1b9c6b086eb023200a4017808106de22bc41e80eb022a35942aa9311216920f60348d6d025e353410d808f0dce358403686eb0aa215cc2bc856d100a358c6b48d6510f212642f9907509ad18560978d4d022635549888d591aba18547f881131aaa22843738d61025e3534014802f010215442aa80eb1aca043c95e8c2f116a354230acff100d235b40898d55025e353410d86e71ac21bac08c803701d20dcc6ae8d5707da10cc30a88a10376156c3088d630ea614ba034c1131aaa04bc6a680691ab23fc4988892c80d301a407486e71ac2044c6aa86dd025e353410d811901020dac6ab8d5d04ee4ff421983ed10ba17b4638892d1ad2359c41e8eb11042359449181ba80d31b9c6b081131aaa1b740978d4d00d2225e98886f080d31b9c6b08563022635540978d4d0436023c03686eb100642445778d59112e01a47c78c2e95df04bc6a681131aaa356c3738d610ac6086c375808f00da200c84886dd05ca4e046a9492d8dce35842b1812f1a9a086c375808f0226355436e90b28de31b9c6b0812f1a9a0464014802f010203b475880eb1aca15ac2b38d69191a358a089c6e71ac204bc6a68119005200bc01a80810de2044c0768eb11fe235946ac836d22822b4c8ab82d70ace35b46b483e71ac635ac3698c8c82271bc4089812f1a9a086c04786e71ac21bac4968d6d1ab60b8c6b58c2f0da6447a4dec56b0d0619a2496c08f025e353410d86eb00da1bc408980cd2062046401a837505ae0f9c0b741138dce35840978d4d005200bc01a80810aa2158c2b085551ada35a46b283750226455c16b80eb021e11c461746f18de235aa450c12f1a9a023c10d81190dd642d2378c1b10dce35840978d4d005200bc04086f106ea22bc45085510aaa03ac6b292bd1e8e04540878d510fc6356440990a907ce446a450c12f0dce06c43788375115e1b440978d4d0436023c3738d610dd6356c171911f185d1bc69f3892d0de21e3c09a46e7825e353403686eb16da2bbc3688c99137a35543768d6d1ad61b9c6a7808f043634f440188a129ee356439cc75f0e7134f657789bd1aaa0b44014802f010203b475880eb0ad23592373c13102661b9a69ad44b1aa9326601b855109c526f64de812f2921322e0978d4d005e020408a8d5d22820fb46aa4c858dd63f9c6ab809121092bbe01b84e6937b46c42ba8d69025e35342a882230ad2359475881190dd615bc6b180932169217e6f690b29033206446a48578a2235aa421d4f71aa91856411883f04ee0fa61f682c2825f00dc42f8d6d025e2bbc1f4885f1ada0dd46aa83731aae09dc37586151eb20b1230ac3e910be35b41ba8d5500de04ac6a78d5d06e6355c219827706de35647f8885701d2023c3758119006e20f441f90d11042433c18481bb0ab61c244de412f87d2217c6b683751aaa0dcc6ab827706de35647f88d5d01d204ac6a7812f025a1bac5b686d10dc6358430a88430589217e1f4885f1ab20dac1b68d571aaa321441e8c8b0da24fea645cc85107a0fa442f8d5906da35541b58d5704ee34d41f480e9006e13aa642c12b1a9e0fa442f8d591aba0dac6ab843306da355413b885701d21bac08c803721a2208418481bb0e121c2c4dec6110a5e358a42fc9bd1ac2217c6aa83e901d200dc16884ea937b26f4617806b0256353c6ae8ff110ae023c37585631006216464284771e8932167f894df1ad526f60958d4f07d2217c6aa8d5d06e2355c2198d5d1e62354423b8ff106be0b746a948979fe21b749e292fe90bf00dc76b8ff110ae01bc0958d4f011e1bac86783e901d200dc2718d611a8e396a42bc12b1a9e08746ae46ef9ac61b4485d43ef9de630d461743e99aba1bbc6aa806f0256353c047812d0dd6046401a821d112e22bc42b90ab07d215442bb85790ae620146b08d691ac622143098c85093210cc69e851e87d3215c8558897115e04ac6a786ef1aaa04bc096803516da0fa436886e31ac218541f78d568c2b08743758119006e09dc2198e7327f606ec2ad883d0c22358c868852f0e120c221f7c74d131d0fa60178029010203ac42b90ab112e22bc0958d4f043a1bbc6aa812f025a046401b8035137a456c1f48d632132263c8148d570c224eba1f4c037112e456c457812b1a9e08743778d55025a04bc0178029010203ac4de885710be42ac08c803516da32644c78d570f8610cc645879503760fbc1f486970c2932660378b6d0e121f0c3ca87191931456e44b88af0256353c04786eb043a1bbc6aa806f006e04b4097802f0052020407589bd100a221442b90ab023200d46b4915b1ac6184c64284331aae263c384851f0932)))) (q (q (ReplayFast.packedGroup 6 0x35940758eb10a2215dc2b98d6106bf358c89888790fda0b166d182719e5a38246b5835f1ada009c03986531aca043c04084a90ad203ac6a98d351ad61d7c1aa8f311aa21b5413882c5107e44d21afcd6b004e01cc3298d65021e0204254856901d63fc41bc8f311aa20dd41b98d551aae357423b8e091aa60bbc423835f20820fb4482446d88da0742254c6531aca043c6b580271e62354403980811ac21cdc2548d6d0ada03ac1ba83731aaa355c6ae93fb107e215446d92fe895338246a9944b09511cde0878d6b004e01cc04086d70da635546b6837521cd194e69a865306b23fc46b58f311aa2085439b8d610aaa13dca4947379e62354410a835900de35ac3b18ff10e6e3754401885920091cde0498da68e1b155427691748be30de46b685731ac615e46b490750932024c0388eb10aa20af413d82831aa6355c1ab8f4d1262200c8678763109e432c18384d709b21c342f886e08e3b35642b78d630aea35a42bb8d6d1eb653fc378c51100d6024c1ae855114f91b9e8cc88571abe42ec0228d631ad653dc6ac876319bd11b6218846c8c2b35341108d8089bf1a9436644718c7e167a164c0f71e8903060138ff11ab23ac46b2808100f60fbc45c8d6101ee35446a680c10bda359c0d08d5a818335340138ff11ab23ac46b2808100f60fbc45c8d6109fe030405e80bf059235a48ab80771aaa1b5c97c887709b10b266a680271fe235647588d65010201ec1f788b91ac213fc06084710592540c03b86d71aa911c627f887510f240c43f68487000a020a1f7cc2f1fe23564060836f06da0dac6b68d551aae1b549fd83ef1ac213fc51c43ef985e03dc6a891fb1a9a3fc46ac836d1aaa35741f6836f1ada1b541b58d5727f6429c3f1884120623ac46b280bd02de0014041850b232a357a164c08101da3ac46b280271fe235645698d6d117203ac6b0856702ea12646b1417589fe4a92099c08100ee51046ab87e3114e009c075914106ea35646b6875f0abe1cda097c21925b1044e23b8248819704545694029985e00a46ae80c1019201dc034d10f1aa900a670c808100520dbc8ab40299aa230bc6ac80690aa2020407580291aaa11c46178069223635aa034c3751aaa00a645a8d5c80132db401b86e71ac201a46a78131026600242a885630ac2156c6b68d691ac6189c846852e801301a46a7812f1a9a1bac08c8029005e020426f8d690de2032c0898d6d0c2a15e407580091aca4af48af8d5118963562004c0cb09be35a43eb86f1001235543738d61025e353437581751aa2085441e41758dce35840048d551de600bc01481131ada137c6b493f91ab23cc46178f591219044e06584df1ad200a40348d4f02ea35648af8d650dce35840048d550dba1f5c378812f1a9a1bac08982151aa23cc41f741758dce35840048d550dba137c6b480cb0fae1bc40978d4d0dd600a40178113042a35447989155185e38c46b240cb8de200246aa86e71ac204bc6a686eb01961c746b686dd05923572065c0e90de200246aa86e71ac204bc6a68119017a3ac47f88d651ab2322c1b7836b02ea35b46ab881b0dba032a38ec6f1001235540978d4d0dd604641b98d5d1aae08841f6914c8de300246aa84df1ad21b9c6b0812f1a9a02042f68d670de23ac47f887d71aca3564074868319160dbc1b586691ada355c36e88d527ae1ffa378c12f1a9a38446ae86e71ac204bc6a680091aaa0fb4378871d1ada18547ac86eb001242cc6aa471d801235543738d610dd61b7485986e71ac200246aa86dd0e52137c6b480691a9e00dc04880930c36355c6b185710c4e14bc38e8db88de300246aa84df1ad201a46a786e71ac200dc07486f10122024c6ab8d6306e6189c2978d6d0e3a1b746dc861a8de300246aa812f1a9a01b437590cf107e1bc46b683732252355a378c6e71ac21bac36e82c68013137c6b4800906e2355c1ba8d6d01221bac1b68d591fe204bc6a6806d1aba088440288850ffe22a441580e901021bc46a8847704424eec33447ff80d2353c3738d610c22189c63b8d628de300241b88d5701221bac1b68d591fe204bc6a6806d1aba0884402888506ea35b407484df1ad201a46a786e71ac21bc42f68d670d0a217480e8d630c2231da378c00906da35647f8812f1a9a357411083711aae024437840098ffe137c6b487d700d2353c0998131025e35343758119006a2db40048c2f1e62354410a88191ada1b9430a82d707ce42d240cc6e71dea3582004c6e71ac204bc6a687ff09be35a43eb86eb023200d440c8e11001121762b88c1890331b9c6b084f909be35a40348d4f0102024c0018d6300fe15c431387ed0cd2223c335858a801301b485a880522260f9c43c800905ae1b4445947ff89be35a43eb80691a9e1b9c6b0812f1a9a01b43758029005e02046b291550ad635440758215021e30bc3ff85ed1ace1a0c33486271ac6024c45487e31e8e35aa3ffc6e71ac204bc6a686eb023221cc3ff809309e6386c6b147d7805200bc04080ed1d6203ac2b58d648de31bac08c887289bf20646aa86e71ac200a40178081112e137c0768eb11fe235946ac8ad306da35b43eb86f089bf357442e86e71ac204640978d4d112e460440e8879102e20646aa82230be601a46a7813100da1bac01a90d922f2004c6ab84df06e21b4416b87af0805217644b86e71ac2) (q (ReplayFast.packedGroup 6 0x3040408d51257a02446ab8fe70da209c46178013000e03b488b87e310de229c6938d6d0e7235aa040c271185e023c6a7800300f23534110800701da0024040847723fa445c0ed87e303a2216c218846e818301e46a68d5d0442001c07680d104e230bc00483e70182355409980910126003c6ab8d63050605d46af944f0586354a162c68510b90b0e0b7909b222d05d6099800f00060f9c03c8d4d0442001c0768271185e05d46ac81151aca1414973807e82eb04cc0478d4f001e0f9c03c8d4d0442001c1388c2f001202040ba92bd1aa211dc0b790f91036076c430846c82eb0f9c03c8d4d27be09c461787e3283504ce1f380791a9a088400380ed04e230bc03588a9219e1f8c415881702ea04cca0d8d5e82eb01e46a68221000e03b41388c2f00d600240408d65257a04546a88d59215211dc9088d4f255633aa099c0791a9a08841388c2f000e03b406880cf00122db46ad83f507f604cc6a9804310ae4212099c27b2171030603c8d4d1aba088400380ed04e2443c6174079801202040be912300f235847ac80c11ab20d641388c2f00f23584004808102fa270c00380ed1a8e1f42060cd5d00f23584004808102fa270c1f380c11aaa3d6400380ed04e230bc1b281111aa2085c08a8d6509f2217a060c00901023b6c0be4079a3c60024040817d13860f9c00380ed01ae09c46178b6d00f2359495e81151aa206bc6ac83f907fa0fdc6aa8d5d20ee0d6410b86d11cd101e66b38009010205f44e183e7000e03b406b8271185e2db428780791ab204446a881af05be0ff41fb8d551aba41dc1b282170da2217a03cc2710af6001c1bc91fb022d001e1628d61070a001c2ba8f5b1ad1001e1c280071c223532003c3711aca0d7c1628d6100f203040998d5506b209c46178009010205f41f383ef0fc6429c89482c3058e355c00386d1013242ec27280eb1ac6357c1b981751ad90fbe1b88d65058a35841388c2f283652ea1c2c3711aca0d7c1628d61018204cc6aa835904e230bc7f883851abe011428290851bda024c3774385858a358424e82c51ac2138c1628d610ade358c04984e70da20fba1b8c2c51ac20e141b88d6301260fbc1628d610da237721f7c35f018204cc6aa835904e230bc7f8806b29310e166ae8225042e35a46a891a5050e404a1b8c2c51d010d7e06081331aaa0d641388c2f1fe20d7c30a8d5c86bf00240408370858b0024040835f01920b141b8c9c302f90d7e1388c2f01823fc40998d5506b23d643298d6a858b0b146b280c1026635541ac8271185e3fc46a68d5b06be1b441b88d6d1ad613fc32985611ad200a41c28d5d07da525442090a720621f8c9b08005285d0e162f681a11acd0dc61af8271185e03040998d551a9a0b146b283591fe230d42b1892309fa17cc6b38d690d060a1c808435f818204cc6aa835904e230bc7f8806b06be35b436e85630c3652621afcd4d058a359406081331aaa09c46178ff1010235ac36b84ff0c3624348978d6900520d7c6ab8dd927f50d7e4bc949e858b03040998d5506b209c46178ff109f215547ac87d0826703041bc8271185e0b141ba8d6d06be3594099889f1ac104ce16283751ada03041af8d651aba0dc46ab83551fe209c46178d6b0a220e141688d53217604ca1c2c09100d6010c194827300fe1f8c3f590e110b20c1c87e8387070a11941b3c72d11510d7e16283711aae0dd46b680c11fe209c46178d6b0ebe35dc6a990d7070e1c2c42a8d630fce14c490a8d5e826709ec0608271185e0b141b88d5706ea35b407480db00ee00246b1870b026648546af8065007612742518d610e4e13fc36982d115fd0b1603b8081058a359485e8d6306ce0d7c6b04367858a359403b80810ad20d9a1afc2c51aca01dc040835f1ad215ac1b3ce1901d50d7e1628d6500ee35ac0608271185e020401380eb0ada35b4369835d1eb644ca162c07701820de41388c2f010235ac013851101d60d7c38e8d610e0a35b42f885790ae60b5c6b48d6307ce3d6c84e85f31e7650fc00288790fda0b121afc271185e35ac060800901020d7c6b086ed0aea15bc6b68d691ac60b4c0be83670de10d7e3688271185e14440608ff10e0a35b42b9835e870f0d5c1c3436784463532060c0c11ab10b262389036858b13e479e40c1818235aa0bac50519be125c79e872b0fc621ec28e40c19086030401380810daa1b5c6b68d6106de4312060c17504e230bc03b8d5500ea03046ae83650c2905d62548d6d004e09c46178081058a05d46aa86f505921fec0758d5707de02449fd8d5d107e429c3f1808504e230bc2858d5f233246ec6488d6882eb0b142548d6d004e09c46178081228215446b084ff06ce35942b38d63093205d443c87ed05b2354c021808286cf3ac41b38cda8aa315441b680270012020445c84e11aca1cdc01e902d05aa391239bc271185e0db4013808111723594288875d1d624ad479e42c5858a210a1b3c271185e13fc02185510012020472c807f1ac61f8c2b8886f1ad21374a81909d269d0b162548d6d004e09c4617808106ce0b243fd80eb1aae0fbc9fd90a70fc60b146b085630ca50b161388c2f28620b12164c367004e09c4617808101d2154416486531ac222e42ba856f1aca35a46b185111eb6366a329c4ff0fa10b261388c2f05920302254c02704e230bc04080cb06de) (ReplayFast.packedGroup 6 0x117422a8a071422160c120823b0b7a113c22e8a0308b227e447288e908aa281c3b5876506fa11dc39490e92316047417c814727fe201c1b38a249db31ca49ed4ed7889e1efc76d451588ba288c227845913f2285428a8a271dae116422e8ed913f13b6e26182a522e53b5e22e8a1b142a3b5c22e813724e628443df85b10bba12c42fc8edb0986288276dc45d11ce23ac37f933f144a14ac92d946b0c9208bc76d924f0df13b6e1a180af0e6e1c8a76bcedb143514565118a1b0f7e3b5c09b85151db7285c2d3864b1ae2284228aca23143616c493985dd0bf212c450885830e02145276cc44f1daf40fc50143ef8b060fba768c1b51c6118563df86149d6708bc0ea4eb18b4a06d496285c70cde41e2740d411144123b604e88ec9ce715b42cf4e6d8a2e39a63a69212928f251c1a64e5b855a0e643678771153648d43bb853f18e1396601b802502d5392e0148f909c930a74155803a9c8b517c91e4e3188c2461270fc23f25e50d961b283611de117de2d385f69c37138c2ba84e71e2e4d1270cc14f02be00ea708cf7120bd358e1098d629c13084c9e14c3f89ee30fa6f6c52729e1376604894aa9bab03c4a3947f7843a1fda6ddc55b279d31de08a8c76991315546444069822a01a26d9c64322d1197631a865c9b4f108ca794da5882648ca6d1c03f291d36862f294469b370774a1e4d8f8c7e4d726c1c6372481206e0f7881a9093023442441d9845a0762039c0732831360607992a2867f09f419f4d778c824eaa6b6c45526b535ae31c8f8893fb199c4fe46598cb24d7a6b4d02b232a152a677ccef05e9359e9ba8cfd190d12a631384a89acb01848354d6381e252d26b0c21b290d20fe40b883f1e8647e26afc45108ba3b7a6aec6272051348e1b9871b247533ce07990bf013d11b62368cf309fa13d42778d2288db11b46ae85090a0234b26aecfab0a1e347a236c46d1f59356e33a86170af6145c6724d5986fa1cc43b34d5786f2372a6aac4b1209d354e3b28a5794ae19d2629c7930f161f243128c529aa310a49f94d4f88262bba1cdc44b07351d163a288829a9b19948ef489f88ae227a6a3d3632366176269ec2cf05a61d6269ac401080636548254d2f8f5e3f641df8d969a4f04dc7684d25a056151255dc2d3157533ae66d825504ce26bc3e549a18c7a268266fc79b2511336e31f8e4899331a6437f86de992302bc290493181fa24c2236c46d1f8932367f384409917019461bcc370575079e0a081e6990b132c02f902098ef15b48a14c7381d619943a8900a98e30d4c1a6844f1bbd312e22a8e88986b53243bb4c2f8c86175a60cc06326052db61d783d084ef3bc42198efa803b09dc00e4aff85b21dc2577c8d50f912b9e3b5867308fd2b4e225848894ef1ca43b08e6d0f9928ae51593bf148128e602584b728e202824e1cae70d852616161878f28d525e625985ca9263349463c492d842a0912491c5ff0cb524362d8852b0ba21772141c6a50586137c641827d00ba0d0414149058f5a198446dc7550f892356245848927f21f1a459c1d103ae08bc31548afa3d2138a455c03500723a6426548a780c646a2450c05f2351227e20a92f6912f1cfc4414877883e4dba439c7ad0f9121868c7909722fd202608e880890bf157495c485780c20174106484f819e03641364847884618f40b085d90f2616cc2da8c7290870edc9d38eb290831154a53483d824a074a40dc125044e074a40cd1e909cd2016392853906a100a601488ab16821adc455920a8fff00e418e832306e6133a3ebc52b238d06e602580f103be4adc0dc47d188464b4a3d5c313089e0d423a0c73f0f8d1ce62d993e48e6f1d0c3a0471d898a038a382c453246d1bc61db840f02ba0f82377c06100ae06aa375cf6f1e6e10cc74646e788b20aa48ec4653869a0d4c3df844f1b66152a30ac54f0a96127c29745f18c7a1a522b2c9850881157e04d807706ea387a2a8c09b0ae24b3203cc0791b4a363c1948da0895308bc86f4471877e4ed2236ccf30a0a34ba1feccd929b203aa1fdc3af052a4da417f927903c20f421fbc63907eb1e74a0643ef8e560fa63808764870b17e44704371875a36ec91a435f896229da163c3130e490b0e2958724850702dc06a810920a20c7a138c03b1fda12f4a5141758a9a04ce08480b681831e443c484008103115c246407980f23cbc1968edc80f30cbc1958ed880d30dbc3b683a8807b03fc8eb402995fa1cd4582400980be4d9a003c6eb000e034400480291b064af2014c00904e201a400381170052358c01e8e80805301e46a682710abe157401440698012032403c8d4d000e03b41388c2f022a359403485651aa901a601e8d6104e230bc2ab85591ad235b437686e6807b01e46a6800704e215542b185611aca4af4014cd6d005235a2008c3b90f55002603c8d4d000e03b41388c2f1aba08840349501000e03b41388c2f00f235346ae822100d2030403c8d4d1aba08841388c2f00d6001c076801111521f8c0408d5f026600f40218d5304f6001c06a80d1019e09c4617800905ae1b4401d9367093a358c6b091331ad504ce03c8d4d1aba08841388c2f00d6001c0768011215d02061388c2f008a04ca008cd5d00f2353400180110102354c09987e3214e0fa46bb8d548267001c0768271228a30ba040c37904e20a3c17880071aba))) (q (ReplayFast.packedGroup 6 0x466c90f4d4f8036353a898c01b0f5a114c20e8aeea253194c57e8ab915ee2c148988a67225228ec14a91390f5a316c58051398f8e0a5450f913398b62c0c3a68b00a2532bdc22a91290f021eec8999135a48e4b12899c455036206d450880b5263d44c66b38afb27c644be5088a73a8462bca49dc69b14e61dfc394893aa2533ff47f98a1115f606d4962864b15e5448e02f89289ceb198c3e4465395da194c57b4a93813a145c2a4465395722a4c2d28afd0ca637d40148ad50d362c148918a9505a644a451d838105fe4dac388828f0d7e0a5439485c914ce39d409b840d07c144a62d286e7242e220c00d80270eaa1d5c87286bf0b9204dc86c8dc32539448e1d9846122464b941478a3b21920aa4533465395262ae457e8b0515aa2c0c983828f22462a543298882a2470ecc2308fe91c624b9417c81b5147628441b3911f816a0d423b3d4bf0ecd441e324934c95272bdc55c8a93005233dca5c86ab1cd21d3495982d305f22b547f48a949527169457e8ab915261ebc8838b011cd21d3428b86170c921f32883cab91526169494a828f160a2b543299107252e1e8457951078f5e16941d78a670f8a4f8c324934d1421194e3948fdd0eca1d9c51d857b06f227143298a11013a1b9c0da89d514cd2a4e2d2910715262b547f482f9298a2c02549ca931cd21d3428b86170c924d12883c5a50d322a541d9910689a31a64268511b87662a5288bc73f0e3e443e3c48740a1fb0e64a1a440b80361ebc20550b1806a42c2589c7ad29c5037e22780de858f0c4c58982c6a1f33d5408383a8a1cf006c87a8cd30d4a418c8738282a1eb11449cd50e78586131c18d843b2121283e32f93570f16496a4f8c9f1052a283a86fc79521ab006c86a50d9a9b62bb286bc14d1d6d43463a6942a9d6f006c75b50cd80360a7c7e886b121214316254871ea17f1cfc93450b58cbe1a3a859c74d26893fde00d8095199200ec7f68ed5897a30ba0a8c01b02c6054270dc4531fee0f726b7c69d1add379e24a84b6856b0ad49804d798b4e4a5a6b3c63f25f9325620f936f032a4fca62fc3b91e85317631b926c98af11449f04c458aaa135a534c4611af125f62308ed51fd123ee395916c803723ec00d842f12f9271622e80b506a502f605e807e8d731ae42e249a582ce116ca51879307bd23ee4668de681bf29a492f40d18b623fba03bc795087e520203ac44b1ee22bba039c4290f3616f462e8705216a23ec1578fd30f261e343c883bd051e17e4304860b21663f440398e1b00ea01dc06880df284a315c0d280b723fe08d485f897d138a269433e86770d8e13b428286510c96325462f8d67188942fe17a86f7074600a26a0cafb0e062cea41cc8391a8250847e348fb88a6058447d50b582c231743c99192987f1c7c3928373290120e641c8c3f1a6542ce62e87931b6542be32285dea157191c2a750a995a21c0c55c4df5967e37d45a34c27812e309a3fbc1df0fed429e3dd868ca13b1e6c67d8c28a1374fa42654c3b89e230ea64ecfbb1f9613b47eb467f95b217f456b4013993a004c33f4d7d811a024c6be4f598ce23d6284cc5530b1643d405150979fda17722b1c0710ac64332848c795211b16e42db803aa0f32ac4572846115a141d602391cca0d71a54115868ca0bf22fc66086cca0831ebc185948b1105045e0448267022d402e59d8b290bf62c6a61ccb1b19ea2a2a41fc4d518710fb61f6885306b620fc42a50058d660c443904ff180fe368c02080069fa7116493345658aca11227d5cc4908013e3e2dc8134974b02645d24f89811e44e27adc5e91ac13d662a980ff025e45c27a6c0d301ce167a7a3d0511fa6496a7a2c79b237d3d0e22584409e7b0cec6c14f3b82960812798cf95237a3c22797c55914f93cb65248a4d0dfa291a77ac7c727f21f22779c04101ee451276ec09106ae433a46ac1150b3d102e99c840b11a93b6e31f85971d031ddc2a5810711cd39d63c687910de5239e2a582070a890d9e22e8a1108ba239c5108367142612cc73a48e788ba285474087a111cd3a0622e83671426285450885fd0b463b6c2e2845d14220d9c50984b31d013b6e22e83671426284450a85a308b227e42278a03075e288c94b8a21209e12c497586c89daf532c9f44e6386221acc9e64def8f5e4d5a473d4111445179e0bf869486cf0d9c2f383991a71179e22e85e71442289c22c89f9089e280c1d78a150f7e239c51187a119331bf494b9331156712c473148e791ce1eb422e85e714421a6ca718a2491cf11742f38a2111ce15ec5088703296e264a473c367120a11742f38a210f7e239c36084b10a9e15141a18def0f1e16c42d994c30a5d239e22e85e714421c0c50845e789862aca28ad4af0f1e49821b3c45d06ce50445118a1b11ce23ac50a8a111dae178450b436788ba0d9c22a8a07089e285428a8a27050e288c50887a109aa11ec5118a21140611844ff88830e5232622f0c5ff0b4e192c838451588ba28841b3845d143611644fc844f14060ebc50a85150bc24e4451145159db614522f0c45d142a113c5018a1b08b227e42f08367075e1dfc76d867d0bce19e276dc5831421178622e844f1406115450386970d362894a59874d0e424fdc4ff45158cfa178433c436788ba286c28a9411050e117422c89f9089e280c5108a2721ca0a5c81f8a110e06) (q (ReplayFast.packedGroup 6 0x38fa423c01b108d154600d85509157006c455513b80364d522d7c01b0b5d210e00d884287fb006c1fe473780361cda85ec01b2179002600d8008a173006c85c51318036513a065c01b019509c600d82709a2f006c68b511d803653b288dc01b24a1436600d9152a157006ca544f9f80363e7a803c01b200d40f600d9462935f006c4d7502580364fe27f6c01b28ad3da600d8f689b87006c6e14fd1803648927e1c01b26cd3dce00d92de9ec3006c97d4f518036466a775c01b1ea1329600d8ca49d33006c7e84db780363d826cbc01b1ee5363e00d8e988ff7006c3fd4d8780364b3a1cfc01b073d35fe00d922084a3006c1284a61803645524ddc01b20490a8e00d82a2854f006c15340eb803603aa01dc01b0075245600d8fec805b26ec01682c915fa2454579860f19f6298457d8a6721b24a624a7c73f129e0c4c3c88789238e40f425487c494c3168c9b88787235e29845338a95075a1e9435c909c922b2bcc164844d0f3a1f0431c89bb27c633ec48a4a618f5e4ce462b8fc30f8d26ee8d0802d15fa26ec5308a6721b22bcc2d185971afe192432f866115ee28dc51d82951b0e12c496192431605361e7a994a09aff4ce4648d30f15292986164879d089a3fca4ddcafd005a0b2422892f5137611447f98a610f021d0407049bb8036190432f942913fa26ea016c02d27322bb2016d39900593066864930f07c70a3c09b8237938a35fc94e402d805a08dc1f18cfb0c722bcc56a891594222bec6fc8af687c718fc01642378c8e00b6579802d046e33ec16485a30b8e04dc86c8a6708464dba11bcaf30b4600b41648afd19f62c1456a8afb046e4f8c533423788a217142e384b1026e453451d8295070238b41988eeb152900b61648afd005a2bcc2d18c91183208dc5818a670d3644fc54a87af077e3f6420c93571b2d08de00d85a30cd61e741dc8ce1245e2c1456a8b03142228ec1c0854713622c0411a82370f5a3cfc1f185c70bf21a3c34a866323350f8e09b80c3122a0f8a648c44d089e28445338e4f147530663e0879d29c2299c9878a0f152a194e20c8d2e805b006c57e82c908a24dc43c287870f023e748d78f3f233630642fc8653005a38bc05a91d50a41306600d92528ca7006c8cd825d1c5e19840758e43015a483c2a5852918310b269cc8aed0ca6361c31c82c925fa32445088dbd14cd0b2632982c91b0e34ac6758c910c7233ec57e8ad515e62bec5818a110b46319c2e285c70af612c4a7090d90a8a1f04533851708b248ac17f8a3a9b0f324416490a7226134ae39f910f27b533ae00d865f263233aa549c79d08b61f0249dc14120e524668fa862e85934e64648865315fa18e45768b0512320b24324865f15f633ec57986770b4608d42e385c5096219d42bd905116062a4c51d82ff22161ca43ae8883223624ea549c137206e4a74a7042c9960a0b2499c8a9507662bb431c8a93206e28ec67d8af30b461e9494b86b9160224ec8598b02952718e43c2878124b618ac3e28d8716050b2699c8a950766363c5498db70b261f24164878b147651a492d81b11a5524665828aed15aa447457d913b0c9233ec57986770cea29e494c904d046a15ec5088137096242ac828929d013a2c0c48c8a3aa27744ec8a2514da53a492c631513b8c720ecc7188fe903620be4316898515e6168489d8b02a23b44743cf9356a23b197c56a911d228b4ce454a511d876638c47f481b105f251a44c285a1223a2c0a6a7c7af1a9d361e3948d869b6f09a49fa4d878a2e423a648d39915712a4e3c09356946f006c73385970cc60e7c3b9873f192226ba329d39915ee361c3298a3715262ae46db90f11476284454a81b5076634ac00d841f21e210e4229873f099e450482283df02ba0534a3190d504fa50ca8a0c78d0e8136de57e8a3b14ce436414a8b6c9b0f2a4c8988ab895272bb43298a371526429c57b8a111b6e361c5334dd39f9a4d326dbc41f189528de51b8aec9527374c67d4a37957228dc6db8cfb15ee2bec5088eb121b22a4c5334db7957236dc898cafd27c641ae533930b1475356e9e584b11ab536de51b8ab920d62bdc67d8db6a14f3ff43c08399138a4cb413e8f131bbf377c3e34f139ffa1e043a04db79e26191c6db4f138b4a4f2c2e384b1026e36dc22e80b51d7a083428b8f12a0d72bdc67d8a938b4a4f8c56a8a1115f606d463393cb0af612c430e8a9303d1299639f8a65222d388e0d882f9247928de55c865320d644e48988afd1c46451451b4e238c7e165c22f8e231fe617e485386950a4204144739141016d451631f8597228a17e492a51458b4a165c2e284b119ca145c9008616a26344e43ce93e31fe6450c2fc913115ed450e31f859712de1a5429081051252239c8a0c025205144c69f18a11036a44c289cc01b1cce165c39f8773109a198c3308e3e8df71aac37d51318b4a1714258861d0a2e5282835c63f0ca60fd45308dd31c4736dc57b4dd38036399c31f85970bf225bc83586950cc20e7ca0287729b6f299c6c38a1094c3165c05a92d5073236dc6e98e22946f29849858a368ca74e643295129852a270a823c4612581194e57686532252009c01487ad15762a548238a3b15fa009c01491311c5a485a823c01b08aa10a45774d2ba5da2c0a55dc01b0f5a4ce444184151a9e34ac55d94150e9a411c8cc90390462) (ReplayFast.packedGroup 6 0x1bc2151c459076e405c20782a307b9324e2cb89c525aa318c0328cb4992310a49934c7384d248fa57ec59715cf18fc34a4a9388ba02d4323820a94e70584990408184c6020251ec63f07e928de320825d041207640d448f9a5c60c8a464c3bf046208bc825840890833654204402da73200b21fec5a72721059e33487c8805b059c1fe88f90059118e39f8741109a1e343c490c5088500b657e83fd02ce2ae40168a3b1192118c58182ff298249a2231ca111572225c6958a9515ee06d451b8af2805b118c57d8ab907fa00b442091eb225e2bda51bc3b30b4e4d349768649109a2c0a231cab907fa00b43cd863d206e2bf4231906a919300b439c83fc908f06d430e44638f36114c7f943fd87fa2bf456a8167005a211c53384631faa2bec508823f1af628ec6398e2d152a1ebc99c88830e8219243948b030cf2423c88592c30af6145c17c84b1243e4a7a231c97f0c7a18242318a37026e1ebc6484847a28a0ff2231c63d0c12500c3c58a3687fb2bf40b3802d07fa211c5338ab92276299c8f58ad515722bec508875b21023a1c87290670f5e0a3c2318dfb0e82220c5808b030e521a6438884331b0207a2423c3fd15fa00b4423816112fe42043d7840f20de1efc46448478c8a2a4a1fec02d02ce18f4304840b1bd2284457b88471572299c0da897b15aa25fc7188a950f5e48f466c83fd05f238fc3a582cf06ed211e016860912fe211a51bc97b22020ff24bdc663192523863308a3691930edc931828f055e0a7c48a801b228e525a326c609108d0fee8a18ff282cf00b43268ecd160a00b4326807315fa059c50883fb152a299c1d683cd1a3231ca1fdca6712fe1ebc441841500ea353c55c8455147631cc1fd9132916f522c3e346bb8f5a01d2039c16100e51936470934b15aa23849a58b0522a62bf40b3911f14e610c4470802d15ce00a490b8a3d12f62a5471690c9261e28ec35d8293026e43449398df515ee22dc6a0823f20ce11fc23483830ec61d7c33c910b0c9a232245bc8b7192a2bca573d0ed22aa1ebc84b8afb14ce08fc57389c306f229dc1478c7307b2113c8a651558c864552876c63d22aa10943d790ed2672220c9ab86610e521d9451d86630af6113ca0394c701d545563cd8a9514ce38b49178a3aa2a729cc8a2d065005929ce470934b15aa23849a58a729d5724542ec4a7382ce23840168eab15722c1457d8a111d0e42041c08a3b0dce299c1d783cf026e49cc5398af69d5700b46f4816714222ae45798af7036a169c9a68e310c9245126f4c63d0b6249cca34865f1bd1238601688e10c162b52485d0cd1d552386016860b160a00b4304911f11c2242c2fc909795f62bcc11f8c670cee26c423f8d8d0c9228ec1bc87630ec22bdc22785b124b64532470c8e115f9242e84b88cd15aa242c0b385f914222bec11f90811f9a19da8a6d41f1605447e0b38a10a1db36d47ee50978832425a850c5b128d1425e016860b02ce242c840cad515f628448409066872f0e2c1cb80eaa1032ae456a84611529242e304802c84bf2e943e3424f84be093c80e8ba5038e242a7b6c64524e617642da92d682cf059c39c802c9be3198c3ac87ca9b7339d4840473988ae1ce26abc7c91eda1f1a67bc2cd1b7132562d0913e91c3182c01648db8c9619e20b3c02d1faa059a39cc645262910ae29590a084e3355c6314167805a37c44bf842b04e2059c64a8ab915fa485c016815b0c8a1ce42d885b511b51ce6016815b0052191447085dd23321ce42588cf722993afe9618df4992b059c138842b005a191457e815b192a16c484b48db875e0f3446d8c72992b056c32288e10bba12c439c8c730d8d1ce622e929d016a404c75f84a925a90d7e2958e6884e30d7c3d7802d0c8a325401482d3297237d439c8afd02b6238420c85dd09624b0c14782ef05e6043488f8270a12f16d446d90ec992b059c016864502b62bf464a85b10b6a236c84b8a66992b0d7c3d7802d02b62bf43228df31b663bac64a509798e6270a1afc9cb06bd09360d781ab049a05f246dc45d016a4b5a1afc167212e00b40ad86450bba12c4470835f15722bf456a8a9511b642cc8a6d1531be9236e22e80b51d7e06c4718435f82ce425c0168afd229a1eb40ad929d04b209341af89c51aee236c3fd435f8c8a0d7c2ee515398e64b0a8a6d0ed15f944ee63990e4a12f059c01688e115fa056c8769097051e447c7f38d76a23f4f1c94e50eda12e31ce6398a66a12f299c8728ab89aef117488f427187520dbc3e64167805a3fec1dd83bd02ce1f4415782708e731e3c39c4c958f3617743ca84b127b931ce14a8a3a98bf44ec12880eb0212483a215c02d081719146bb815b0c12097485782c98a7e1a52016c2c9005a1f4c205842b2209102e164802d081623e622590ec8ddf48ec178440ba12e33ec84b860f059200b43e9844b08162bbc3d68e4a881710a40164339992a1f4c22583b90816317c47c841f208a49f456993f326de0ce4377827d06d6094c132814d103600ec18f852d18e543661d090d8a12f0b240168d5184d23542016d39915da4e6456a93990059006e00d9096974b006c5d24c278036309a848c01b2121423600d908c80eb006c03a4d658036359277ac01b1de9392600d8e489c33006c70c4c73803631ca882c01b22092bbe00d8aee986b006c61a4e3f8036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac4382841d056a114c16c93991e6a122c134825319f606ac1eb8d0905fa3adc769802d0742209c270921900523512684c2b11a1200a46d84f35a732364a769cc77099d3a2677f84f91e05392e1b9831c9c371c84391809b21a910862108e1a95d7018c26547a984d626ba20fc41f08a60b9c24442b59d120ad2245c41f08a6122a0d5d06f03551bd67678d91065a3bc2257d2cb095d0f96a29904505fa1bd215acd67083a0ad422987a92732392c1f2813715d5392e15a87a92732183c1588df51b612bae5758b268357502c0d54db1883a3e426a2cfbb1a8a33e42828ddd1fad364e6b3860e8deb1e3457744e1871e0b6407584e10dea31dc4134d098f6243ba683c56911a932c634e8c9b8e561b7a58fd1e9205a22ba41cc0f704910c0e1818838961b1f7c64d44919a12343c7c684f91f010ad66b382b486730bfc51f42b5a06a0ad43078cfb083e114c3d684911f160ce44e08aee8673107c22983390b0625fc5774491a47e124219cc41f08a6278c57742b5883e183c67d8e4b067243c415a8f8b161a2bec59b8b211a3a2cea586cb0d0b062ae45798aed160232c454a42b5883e114c24882b501d2159c2b6943b1f0e3e4c3858f34961b2d145588b29163632c4568449191aa364c2484af986de1d62578cf831e161b5c7ca4aeba0e62c624f7cb031b622c623d4c7a915e22bac2fd8af88f531ea468385fd163d1ea64f78b0c8ef312cc3bc86c0884f1ea421342a59356227426186431da637dc02e801b054a02dc06b81090a5e414a861c9c51aee0dac861430186024f22937c799090549b61ba87c6a16b0ac493a926a90c718248a342a7913a0584153473b8c6a42d215bc9ab09860a9415b801a873f026404a873b069d02ae431839f015603aa935c42324d5499e3c68ddea4bf047400e52558b4e29fa929ce3f0ee5494606780db075141ae44e82a520d652ba78ec69b0d823c743bf511d89863172153c4c3223a1f5415380e2a3fb405c4dd51c9a0520cea138c27113890db61b682d6a36f03fc792515389861b3a7a5c4d51e954476930889d22a626aa855c4152155435e1dc90d6839300bc0e448e18cbe238283ac0f520e922ae01888aa9ee303fc7b8424781fe091a039c45300e543ce3c693569fdb165c80c42c7889e0b1a6f6c6391bd936ce35391c89afb023c6be47d58b6636ca090c1210fa901be03790f29e5f1f4c7f64bd5823e2f52620c35d1e5d087610e8c409f3f0394a034655843e19527cdc04323f922ae01188aa921b18e44864f7781fa49ba01ec219007925c628889708ba318e42e84f718aaa46da123c219048d247e48f911c9adf3dc47cf4d1d8f4235ba630cf771f0213b47c64073883a3184039438b9f4634742798f9a864b0d4c1a8838b0649493e1c582ee9d13108c2298e88a4971e4c2da85b31d320f8291bc18105d940f681e90d71ff600e401286ad08861e548488fee934b1e4c6d9923692a325440a884bd1349491e0aa8e9907c948de1dd81550e3a3d8281ed4ad10e53ade2118f611d6d0b3616692368eaf1eb43ab4eb7a07a00d475b51e3875a478a920c7ad15dd435e211844d21ae4dba91fc56b0ada4d12382c2af02ba1c1291bc30f05191d5e3ab86f2a44f1eb49ab4c9188aa0e54648522588522bba910c56b0ada1f1290bc1af024606b209ac78f0f221e2409a921584621f220e6c1cd242618bc3c994aca427073431842b588b20ad20e4c44f006e00847cf8d970616072407552118cce360a8f3c3c7039211220b1c3a305ee0bd41f583750ee105460b182af053e05420b1c45b23ce0f940b18f6082a3116c0a88f6107bd482e13380eaa3f71e3c2e851f999e20aa41cc8fe708460bba803c2b10d961e4480341538986054a8f6ce5b005947ae3cc8ffca3c716946cc4d2da45a0b5a153c5b5054d347e1d993508fa30ac43e84c6185624ec2181c30318c2347c2818d2c9ef714fc2ee819b185d34269868d0909fe3dea8efc7991fe536e69ab8db8a3af117479151d594c2123a8e6c1790805472625f86c8a37705e49e84ec38f5e0b4c8dd8ec2a3870174030820e9b87370c10751bf816a47228ddc6a32726127478c519b8f5e102416788b6a3031d2c4414fc183624da20a9c64518ca1b3c0a98fc0a2eb16d48ab4939881e009c15889390d96053488d50578c82415a8b9ce9f240945a6846862aa2bf0ac48ec515ba7d2455e65d82b3007545560ca868ca2a71a9c3548154840308043484fc1a7b21e6401386c90f1e1e247e0417b82f609540d2514d82f60ffa8a3c4c3250252ba6c7c0270d9e12fc6c751458ae2239a8a1c59b0b2a03aa89dc7af1ce944ce71f8d38a15f18f40ad825d0c12102c857869508a214fc107512f8a06171288fc6350f8143b60bf83fea18b50ec39145f18c1209a42f850978f7e53ba0b4c79b0b621e520aac16902a9423e24e8f16a103190c83585d90bae12f470c506b8c8616cc48a8e19098a177a450c5451142152a80bcd39020e148272bce570bb125be013859712de30d457e4fc19aca17727c7c0651f8127de2d889f683af04940eb4ecda67215e444146b98b461ae20aac155007537ee2098de98742123a421c7b105a610647ff879d081e210a6e4c1c51f1d34be3ab87558eaa03aa4fbc79b13ee0a02485c7af121634ba6a0c5af212132563d88dc88de305e401d440f855e) (q (ReplayFast.packedGroup 6 0x1bec8174919805a00a43078cfb09ce1de47e58b1709aa2c22423c137084619fc6f6863900e6211c32f8a0f0bf206640ca86911f0e443c4e085930b424a1488a89189c2f20cc85a8d091c2e41146c950b59426285494c8a1a9c2f34246c98eb1036a38c45524d93963a4a645954d0996122c2ca118b0e90672afc56092991591121624285d100e610dc0168d09239a00b48aa88331b0a12cc55f8a9d1da22c2a21bca2715a241e4558843716650db6211836c9a132b7c56c8d4b15ad20ce5658aab1da22cb21b6c3e107761e34877807306da0bbc0449274890b17442118161005a19fc147829f055e121403980290c863afc7c284b1122a1b1c2ec8adf14422d0459a85f913d912160b0864d2806121406d878b116d19fe0b0864307c21e4c4d294031f09174621182b1054e342409b815d029a19fc31c92350ba233ec7c2911b23ee1b322e8c639029a0574423865f2632065488d86910d9a14c44e585d08cff342409b8073054e19fc67d87551c2e2b5c5098b0f13da2bb233fc2a700e60ac431f8d0902ba05346c7867f0d9a4fc488d467f826e12c433f8d931f0519fe25890b9216a04dc4198ad915ae2b5433f907290673f74394925d286e145c17c9209154e17249478832a1732ca458d904f160942d651d8a3f209e2902684c2b10f3a49ac85a87930f1a1e441dd83bd097e131c68490b8a4f3135475045478a8e2ce293acc9d0f8d49b68398b25158223cc59352478e82414a91fc023016d48de3aa8b17162a316c58d51fb96122c5c26a8aec80370edc83792630f7e0a7c15882af003547de25885cb16322c5c19c8f79163547a65918b1525322cd28e6cacd14462cbc7688aaca3772b7c5658a2115562cb421b8acb08c22aaa8cecb3f16822cf47458f78a2bf457c56f4e8b9d162cfa8afd15f15553c8611f864b1e41457e59f8acb1182291a8a0cb25162e17ec59b4fa79fa645047d383e0a2ab28545098d4b144144f6392871f0ea64b1a899c2b122be1b2c3df91fa82cf034c06b8166a21f171c817ca9d163228fc4608abe94b3197c52c87930f1a40ba878c6c525861a645a150efa4da0b5a876c6850f9143362308a30a17300ec06d88b69f0f2b9456f8f8715c14216525933f148d414e40087c6a08b3ac456e50358e7e1dcc29a871ea05f36e4a34502d83aa408e11787c88383199c0e04dbf9bee016c09980b70a8a035c6df500f8f5e1e542dd8def1f0a4f3401d48a3a27a228a7ebce670f5e44ec66c91329f8f399c31f85970f5e46043e0913b19b246a490f80eb1c52099c9fa852e9f77114c0164fb983020bca7dbc03309964fc27d6d1550d213e9e39f876f1a563e662cb85951f32443ca194f99a58e0394334884c9f2f165c30744018f5e0b3c2004d15a1aa34543ca80392045101691b84049a2b435401d8e291a89006e925801b292e416c68a41699cca05a462e905b21713e4e32183b707c20abc14f879d090a3e145464cf98f5e4a841db8e650b6214ac2e8898507c12a5e0da8ea0951b1ebc00d91cd21711b8634c86e0921740bc2268ce1076e1e7448549fb826615124c2c52b053e351420783b70f3a46ec86644858c9a058404c809b090a500a423d0f30e764d5c1f0878b23ee51a2419ca97151a211c4fd46fb9c6226147f441558b6220cc73280730f3a1eb4355816907760ef40aa8cf9187e3a6437d4c498f5a1d346244f9185ca50d24c2c2f9036226127c6c443107a3e2e072919c9f0f2b8c2a38a329f072c6451f8abf153a230456b4c498d561c8462486f284671a0c34582331ea13cd67ee8a2e996b165c80c8cb511cd344e9658ddd0edd1ffe2fe8a128717344c1c5473d8f3a0f843c9878d0f220eec1de87ff122e30fc01d8525010e1cf471f82ed1fce4e7c16b4ebfa7e23afa769c2b10d961e441f0436d86da0f8268ac79d21720f82689cd151a2613fc7cb4d158a1613c468a4eaf847e11f23efced31d5e1f7a769cf971a2613f47cc48df9f4e237a75fd24b0bb93abe28484ef1a293a6e65186909d172b2c17f8a468e9f3abc1d481150a9d1bee81586fb0e9e1efc2ee8fc300b20bdc807882702fa0692744d1e9205a41da70bcb1b20e62ca2700c6ff0d810ce658c8339157d1d9e37e87668b83172c2e085c49beb1ac43ffc7ff091532761b783a8987730ec74d8df51f7213d47d84c3b993a30ec7db84f71f5937d628084ef1f8d36c63818b289b533afc3634d93950617226b3c2af25a10db61dd82f706da0bca6a2c7251c961c7a68dc90305fe255a684c4df1f8630fa67cce651066491a677c62d0c6614cc7009114961b1c2c6fa49c181ca209c6774833806e18dc29694ee904f039406983a88fbf346c2798fa08e7b039418e873d10651d5654185c68e4f1d443e54705932e27042fd89a88dab088c74544e1a1da123a245c5290e4911b652387031499114e67c87df1c2e2c32210c11b28864d7a20fc037099506aea0a87550f8d01ce03981aa883b40ac965925c87cb3a2466643d78c8615320d5c41d08a60f9420f81aa85fb522484280ef1b510ad615a86d50dae3e0a15aceff0da63c2a0d5c1ab083a0bdc38281ab28a60bf48228f6107760ef43c8841d205e0ad41ca838f1dbe122c1eb82f308420b5c0168d931ace3b4c236902b0dda1c9a245c4df1f86468a1ebcfc30e4906ae15a90bf0356114c20e84888357) (ReplayFast.packedGroup 6 0x492c0ae8fd300221eb43ce83df07c21e543df82af0b5e059c81681350f9219a42b5914482bb05742118c9500210576154815d14b23fea0aec2a908b618fc00887ad084631a40ac8a37077a0572154c011147a01cca3082a9244e31241588a33140e2a4455a8adb1a3e2b8a158c287189210dc8af902f05620b2c4fa802c8597503c5128ed116610ac635c8ac08553004451e8c4900e60a1c211864d0cfe240c4ab896d13c6276c14794bc851b0ea46714169a8c200420aed0ed1b720822008d07d0021006e7a890208023006c1dc8ffb0036004422691d9055e103437383b90f5e3f64485812b080500460ae91f9003611343ce815d0f8218e49b883b919c205a40088f8d0072435a008c3b9089a33849b78011053e0b947c5922d0397450c3bb4169803611343ce815d14ca1f020aec01b089a1e74831801b0772113421183dd051e0f7c09b815d0f3a3fcc0b48cfb246d05d637e8fdc82d3419400d415da0aa006e9f1801a818f1d54684401b8846031c00d82a908b24a3467883990f1a1e441dd8ddf206a0d4a0a6c73f1bb6450c929401b8036108c0e583b70f5e031c3ce816102d218e46f68d4d0f820f6c0ba814d02ba0a347db8e3f00760b2c202417582d2072c00d91330136401a0b4c423018e072c3d7801b112e05841db8fab08021e740b4814d02ba05d414f83db1d123fcc67d828d235200b43078c3b0d8e450c0138779132d0a363d78e8e82eb1ebc1db879d23b21efc7db91a9051a00ec714817511410a3601c82cb1b7e0a320b4c0c703961ebc00d889702c20edc3ce82b10d962064353816919f6183c80389391352275c82c897e82d329c476d401b8846072c1db87af018e1e7483792631da61efc14f82af003634ac6f681690d6a3edc848401b8396108c93182af20de1efc0638ed30f5e0edc3ce902d07aa006c1b6860f235200b440c8c3b026637dc714854c86db0edc3ce8fc680373b4c3d783b700e61e7401688191fae006c04a89a911d6275c427883e8397151c0a68137018e0ddc695836d039601cc3078cfb090a3e0c016897922bd121680380970909151e039836d0396031c1bb8d2b08463b4c7c1915f1bda183c67d802d0a8e12cc14782af26e6132c7a085c10671151e31c83e10f261e341dd93ef1a9a43bc7b08087035e0bb47018d870f910dde1bb813706da072c0398e16890b0ac48038d8f01323a944ab437783960db403980c708463b4c7d382a79f062a0c03991bb19f6389401641cb818e108c3ce8643054e05843ea8ebf090a34ac73289a507c20a7c74c937302d2072c2cd85950a6248448a189af1c7e2bfc1bb41cb9cca1dbc3a487c30bea072c71f8776890b108c063864302c23afc26284b1054e0db403984850a8e04cc37d8097128623ac4ab896d109e29a237dc9a507c20a3c87886c78d8e2b2a2a3c423018e05842428f450a8e025406e86148a8f108c0638161090a3d144d283e10ede1d2430a90d30eed121639e83d58e7e3e643b7436d818e108c3ce863f0b2e399c7f9864d200e0db432f90f327ea3eb41f08267055e45bc65a436d9cce401c326879d1fe6165c31f836d1f5a0f5433186611c7e1dcc39f87c3218e22821b6c5970c7e3e9c1b694a11fda20ec5388037004a27a474d436d9cce401c326879d1fe6165c31f836d006e127c810883b22463a6a1b6c4cb190a0abc814852f1d760f82063c4230f3a031c22c8ff300e6230c7e9813708b20aa4373867f1ace3adc6f68e16818f0db421184850c7237b46f780c7026e05842a3891923d117464d489970e0a41ca2a3c161029a103c3d783b70f3a0ac47c2911b1f56403a063c36d090a37bc6f686390f5e0edc211926b0a8e17449f789970e0a031c9f845d1a4c60a7c1db926b081e1e748488e99130a416a2a3d263053e1ebc1db879d19f205a2242c36d076e1ebc3ce848503ae05340b089c10a8e0a3c2e84547890a05841b687af029a270409b840f08460edc3ce88470e9e1b1c37d90b51a12364c3aa8eb10e0a402c5228d150a8d1d3e8ec87bf02c20edc20087af0f3a44ec453807327e21d3c7a882f7107640624e0c40f076e01cc3ce82b112722704352911b13b6240c4eb896d1fea278a4e0c8a30d99211e09b895714622afc5608ad1157234542fe926c890b108c1b683b70f5e1e74931926b051e40b424285d18ba229ca37dca23164a2cbca118b368d8f28845968b2328462cd22e8c5d10d8e429401646c7964a2c5c35ccd4b005917465108b3d165a2c8c0da802d0052206493c44858846498c14f906f0f7e0edc935840f0f3a3e4c54689db1206275c4ab89c913c61cac208436d86da0a3c2428ded0ba201cc363814d02c23a6498c86b88d8f0db414784850ba201cc42386c70d731ae456f8ae118b62b9235cca7313821bec7578b4516522ac480592950f420ecc35c4eaf98b6288c5568a49166e118475746fb95561bec8af4a73959a2b2c62d8ad09383270455f46c7908e0db414784850ba201cc9398c5d005a00a42fc84b10d8e2b7c5108b4113da2cd2423c36d051e12142e8807314e6283c7c3919d205e43c423ec4b300590db61b68137084619fc24285d100e6211c8f490b508fa2b6456e929915ad11f641989c108fa2ca494c8b3a88fb11f459b86fd208911f611f929914822a7c230847ca08b2cdc5228aa51fea1bec59c49c1953a))) (q (ReplayFast.packedGroup 6 0xa5472f44c58eca13143874e539ca60cc272fc01114a1392664b91c10a6d325e2a991268ac3204c43785f30ac2325c2434e3b808a01fca0d80f71d5938a629987c09c431db4830441f8042107a70ed03b202138668d292cb0f89385e1e1905c9c0700d401082ba9a373bfc2b08f0681bb037401984eb004e02644eb89a912fe3d2c68d89da89931e3c2648914869b39241a64dff85f23de26fdcb010bfa2c5a161c7990d4a33741614df18c964e3a6f2c7971ff934263048d089b9719040ad84c329353726068883d2805370e8d290bb09ce129c3154ce5a176377490c8ce49b7f1a7436f4db9896236c614784de9b531a9426f852b2279369e2fd864b1a4d364e17f8d699b6a1c426b3ccbb1f7a36cc01d4c659bca31926adc05d13d135068c083a3267247543bb4d278b4a356a632cdb31c32319268fc6a51d893146766933918a2407411893d3091d34563518db327c934263ab851522ea52ba67cc6a527b512b615d9465095933c625f84c71dd5338e7e1854a99c30d042a64cb58b4204dca014c95816a191c94e84b1249932165128141163131d658b8141144531a651f814113d5170625985c098c306d453d43bd81ae14941de90c4986b220c61a8dfb055131467668669267130d6333933894b30f0452c4b1f852a52f2262c57b0a2e15120b2c7571ee613140b285de95ff1a6437f916a951b2a2c37e8a86950735fc1a74a7380ba04ca538d02b1ad215324b0c7af12c129a69c485d6895f16cc2574a65877e491252cc29d1cc527ee32189fb07ad28de3d0915c93eb05e46e449cf9d9a44ec4e0d0d918e51ec60ee90fe8de30a5449f452180c20aea16ac59d015a1482167d4e91bcd0ac63d88eeb268e100c16a86f081671ebc15840878c121d5c3d7913b0f9219840598401010e0aac7754087859e493a033c08700cd14a63c98e56899f00fc7764117803e3eda059cf5101d60e5c057811680cf02cc0af84c500cd12be25e84cf0a5212ba4d2d30722d922c63c5878f11611cde717825d215e399c32384511e56052c05889a50f0e1e0c0ab80ad0e6d021689080848e6f52b439b49a58c8e40842a7920f0a522baa4c2c2bb04fa45f2215c529007507163cd85b1085614ac6f9946b24b6071486a93db0f8630fa4bcc1a103364a7248cc64708a2388448c495185be1bca32ec78b0cb924fe9a186c2927316c449c414b8386052c10449398cca500236ac9390daa387249cc21b043e38ea0abc4cf0e420c6c01d40b182ae02c248cc52b2515242e1ca8080918740fc69390e8906720cc7b448b1a48e50ca450c2a92005211e1d08c72908705041e848418d6e00b241fc44f06261eac059848b1add20ce18d8d6e90331e6c6ff42c78a560b1a402c2f90e491f4689d82a911051ea634c916a87430e841c789cf01d51abe1449266859b1abc166448b8d62122a3abc5b31da9093e2bc824e8e9f10f4793412180da048239ec59b202d0e161c28cfa8df73d7c6e1428180220a02373c05b1fed1b1e3cc90e68d7303fc77b42cd878a0b32356c797213906e610981b88cff10a4a2d465986ba49da181c30303463182329c097013618ba326c45727351746228929e8b5f03ac13381a68a8f3f0c8b444aba0762e92242c3811b95116607a9098886f113c48f8652884f386462e44238b4645720d7c16b035d103e2098c4a881b47cc82f44058e7e50da1f0c2570f510996129826505950c46227831310090b0e29593db05860c4401d908d1d26496c0988c7487bf198c12a869087bb22c48c843db845e03aa1eac25504ce1cda1dec56d11cd0eee420938486ef088c32c436d860600b216ed0b105090b4e88d90908597334c15442b18d061f22157c72305531d4c3a880ea854f0bfc152c91b0e210a7e52088c115b10a361468a9f0f422ab2146c7a30f4a2c92126d11d054905a65938b390bf62c620b3cb35144208fc56f415d8e7e471c38f8789248d056662a8c3482a3286c54c8a12826b192c30b40c781ca039c6f8401180221eb406383b9089a33843ce903c81b71c0c3bc40c78022109c00880db0e8a036c1db815d018e04d4211801105a61eb47ff840f0f3a054409b8159053e17446a04159876e00441698fb91cbd054600882d30f5a3ffca30906f24c61efc1464135802216c4732884281b7108c09a815d08b6031c31d893f02a2004406d92d302b200dc2db81c102fa1ab431d860f0a4e09340d48e9f0c620b740f886650eae370a09ac0db018e0574211813508b24a347e983bb077a04dc6b385d11bda00ea09ac011050e036c09a807302ba0044a30915f1f0633ec01684b3209e36c43bc4155a60e1d7c9b540db88462544063816118ba12c403984231fa639940b4801101b626941f0828f050e36a48af40db818e108c008828702a9031e0ae801102ce314406d8745054e04dc85a883319f6031a153c1670846498c83787bf00220b4c3d68fff01b651840ae828d853e103c62883b70dce00443d6879d0c1e00b48d48b1f1f0a30ec421803b026612ac2a6416788460044039828701b6059c6d38b130fa24b4c147915f051a3e0a0b3c0db00e6057421181671fa604dc70b428d805a12cc6d4416781b60574039813502d20a9a09acb130021036e2118951084605847e98073002205741438135012e025406780db11d625b4427828c826b05844d281610846) (q (ReplayFast.packedGroup 6 0x2b3422881db13a2186c4eb8aad051a11a41d683e3088246bc20a848306320f3c13a81370c921c9c62f4483810e35045664415810e2b3418991d716863d9c59e43e382e603045708aad08d20a341488b2f164a169c04381db13a2186c3c687c90c9209d61d6813f079e185c24d83cd0c3209d402687d88523021c566920322c105ce0608ae102e62d149608a4908f611e411a8379253a2b144e241738c82021c566845102e63c8c2cb87371a81021e14883e3010d0c8e872828f1c1d0c86190847a810f03045708087155a11845118483144603045708087155a00445438e31036206d4597865f0bea36f458b408781820a440438173166e10545118ae1267219245928b010bfe29e2043c41514460c8c5a1829100222a1c1d780c115c2275c56383cf162e04dc12687d5167a1a6c2738b0100521b0420c8f81010e13b42778c67166d12263e487c70c921ca433c84770ed10fd66f08dc725390c8e19183f5082b0a441f1c0c115c2004454383af21ca0f8c1e743f580222a1c1d78a23247a06c40da8b2f158e2c5c2d8946a8647030457082f907ea105451183230907419c59b43238f5e37bc3e48b2506462cba20ac011150e532c148845d0182287457043f585f210cc1fa829100222a1c872828f1aed0fd60608ae10f5e0a440088a8714460fd459b90e51d0e0a3c1bc894687eb0fd43e48b2f139a2c92148c011150e0a4459e925721c90a4620a84831492004454380c115c210c45a283812582439423083f5051e0a445568b2f13622c943d788830b4e1f2439485790c921da47f1861901fe154c21992352126414c57c8d3d1ddd120e5248483165e12245a284159492004454383af0862030457089d71ace00d4916831d080a1052244c0c1166e004454383af15c20e048728e87079e0a3c511813713562c5c6d38b248907030459b8a4900222a1c1d78ae109062d141c092c121ca3a1c1e78461051e288c09b8aad16023d3c4fa8d8e890729240088a87075e03045708d2b082b2d0c97290e508c20a3c55686cb0d2e364a1fac0c115c211846f78aac864308d4461417382e6113c31f88e1195505ce0b980c115c22b342308aad11c24ce20b9c32102e62c5c3cd863d245e10541fa8a86882b2b3451190e9036206d48508b2e82e72c041908a2302e616f40088a87028236f4566840f0f322fbc5c58e59032e066c57593790fbd103e2278ff2864311743208f2309061e6c1cc8c928183346419089d701820ffe6328b3c872743fc59243238c92504a190cb2500222a1c1908b1718ea168c6fd85c6818329240088a87018238b45564321949235ac0608aad1a7e38b459e40c1913e030217dc64b0cee08d48b240c180220bec5668a2301822cbc0da8321150e0e4c17d8323159903061908a8701820bec56683ff28d606c48728323a47a0be419143ff8c721e1481b4321950e0c8459e925707270bec8728acc86471154147839506950c8661a80c185f62b345a18db51b4a0c8c59e8a4905fe0c844eb84131e72246476687af116e34f420080c119e21b22191c41114910c866d48b4506421e2c20a82fb1a62312c1ff8a4927162004191937309c21224247908b0ee6008c49481890b2e17648a08daa864336a45a282fb1a620c841c9841309124ab462587bd11f10c866d48b4505f6103c19044099a6246043578ecd2672377c8298409046209f4a288d7f1ad936a63ad88830f5e0dcc45b4cc5998a1c426b5c011150d350678a80e1167927d61e189f49a2327fc0a08a9c9a1f2a3454246d3899a1b4c17082e7056a3b8478490c11f291b4e68886d31a1d31463ae858c986b334c3758413110631441328c3498f7184c32a46eb88260bec91986eb139d23be06585790d211bae00880970062026400f8095004e334c15d86eb272a23ba634cc6914510bee22583bf05f6353a579cc7b15e534fe22b87991ff12c169cc8b049a7711448ef8fd9253e315c0e18c7b15e60c6c18786bc98f7131c26f8fae95e7446c7d98f6886231a9418884de9233104c6a04857874649a43bb8cbb245a50d418f8f2e8e874e645794723920a44eca0a80ea8c9b17e4826440780e2024c2ad90ce837f06fc320864d08a23c8c272825d238506fe13e81bf245a0c720dfc743080e06fa38cd37923c21dba0dfc45104fa0264323871922861c8c0df885709c91d0e35e93728e473c8c6af94348e3309f49218c428c9b09f418e92c926e61d0c3b844e584fa004415d42c3858634ac55842c3858613942588aab0a5639a46c28aac89cb1d6c161871913fe2aac2958ebd145e397c7348c5b15590b0e3cc875b09ca27fc36382c30c9a2a42363c9190a563af46d442c38a5639a45568cf90e52250c25f8a9505861c0479a44e5953e14ac7348aad0022294467c87510d4a076c50786c7050616c42dc84e5153a417c54a8fa90c1e34ea38cca0f154a00443638a51153e16842d88d3f15391b1e0ed8ab10e4612c492d852b1cd22ab474787c30d8e468c6b546c78e4612c4a35925b045e1c643638c7b0f2a36143cc8aaa8d8f1c8c25886c71ad53a3e2958e69155a2ac439184b119f235ae6c28aaa8e4751ac92d822f036214ac4a18d6b20a2320c08480eb00221d4c528872305f20c6491e8a8e91b740fc54747b18f62236a37dc1370df53a2621492928ecf1cac3b34e63a056377490c85449cbf) (ReplayFast.packedGroup 6 0x361c77c80d31afe36440858ccd0fb2368c3f287f1007e000c3c6879301da03540678bc9199631640508327065601dc76781db1de239c413f806505020c740f08db709820ee472c8de2824f033c06b80d51b0e3be40698d7f1b22042c66680030f1a1e4c3ec84e11e0603b45e489291ce231f466581e1064e0cbc6f18ecf024e01846b2828109261adc9db492981a6035406b8d7f1b22033c6c38ef9021633343ec8ccb00ef000c3c8878d0f2603545e48327065601dc77848e1999a227e3ec91188fd700440b545d18ba2378a311c5ed030238aa22cc83d1ce1000e2708f030c463bfc03885550fd636440018efb02163aa40868ef9011a1f642708f0301da0d6c10b88e12259000e3f58d9109c23c0c3118eff0aaa000c06b80d5019e33343ef8ea91b0e116477c47df9b22333401f84e11e0615543ec80ed11f21fcc43f888b0b1619ac81d861101da034c4c080a11b761f7a3f5c7d9020604146668ea92232041475481071df21fac42c889f18f23bea44fc1071df213843bac8e11e051ba623b8f77091e2562311c623001b00346c846239792035c0018f0923321f642708f0301da1ba477c810d199a24a43718f0b0c461f0c83b46e38ab23142311c4e1013a000c5e486e30a92188c80c903a8dd3000c2708f031792035c78487d906f21d8c8d288af160a1ba43ba44598fb2138478180ed1e12368c3b192b48007000c2708f031e0e19c4754810b02220bd2001cf0700063bfc0068d9108b23aa435cc10b113d1166046807109c23c0c2ab87d901da086422c86b9219e23e4666810d11c23be222cc459199a04344a3c5911df124a644588f98fb2122a470c7631e110036083810305e9000e783800d0005122e3f38da2801b138478185570fb2003444587e70b223be4083810d091636422c8c35b1df500363ec84e11e0603b42c5400389c23c0c78385570fb200346c88103020e041477c8591199a3aa42708f030fb203b4035888b110e1f9c01e800300fd00362708f031e0e155c3ec80ed011a0034715806d044622a48b8400d89c23c0c78385570fb203b406b80d5019e0034754810b21c6333477c803f00fe1fb444785918b223c2244fcccd08b300fc2708f030aae1f64653400d811a13847818f070aae1f6406a889f10f600f40358001001a33340868ef920563c0422c851d064e0cbc19587091d9e48ec778489f8fb2138478180ed22e11f7e6f185d11e011f662708f0301ae1f647848503230e3bf23ecc4e11e063bfc3d8c4f71e111eae3fe8737842a1c9e0c68e2a8d5f333477f869789fe3c22326c50b1e1117562898f088ba3076c0ef8e71024a17522b2cc6d1ce114a66658c59064e0cac7678d231de11386087811505e9126e10b8efa8917368c6664483972a1f0221bc79726e10dfe8a186f8841b388c10640df838e037a1a8c46107e90c9671f81ca83cf0ab43679411064a52c43c49153246a396c008939706a217e4258808706ce079c21b837f0962193468e8b18886f2c6c20ad04d16510d4622782ad22a61b3ca08801106a21054043836703ce1c041f185fd16351056156923522a6504436794b10d2e0d4400889ef089e021c1b381e707c61e8426a85fd19362c6a1a8d21900220d44258808706ce079c3808c3886a3113c0088fcb06ce10540f34325855a1b3c3cc87c10a860d4417c923515360c9426394b10f12454c6d991eb1cb650440089397010e10dc2418f7922da2abc58c8cff1449120e58d8a8b156233fc51344638bfa4e3a20ac08709aa0f8a1ffc63f09890f8e5608b091b7a29d21bfcb0919ea29d20f3c44f06ce299c5768dbd157106ce65f8a8a82e70b2c3ac401b8c7e1f041a3801a81832b8c5578461159d02ae10b88a8810f03045708087159a02ac511817303662c5c1bf8b37047e00445438c7503cd0e4e0d980ab00222a1c63a930f15590dfe0b9837f0f32021c2078acc86ff02ac0d98b17167a00445438c7514b612cc58041e7a61e079c556829183624e1a0d9c087159a05cc2278cdf01822b840558a23166e06cc59782910bf237e45924291966e06cc5978173010e2b3414881b107250a463ab8643089e4e142948d96836705cc0438acd0f3618dc9174173949202ac5118173162e00445438c751c9e2cf452d8abd09620a3c367417393ae0ffc0608ae1149205cc1c0837f06f6004454380ab1446274430d925713860f341e9877b026e1b142588c5d164a2cbc13a8b371fca1ec487f85530a0606cc89642758c7a526a0b9c011150e29240608ae10156288c0b98e87166d05ce3218087159a275c3048d0912f6420459e8035078a45446e885b105f21592055c087159a05cc0608ae101562d14524838104ea2cf42288011150e495c6e882f9162105ce0558275167a05cc1488b43096200a499f4291816a05cc0438acd08a20c4c24587ab00ca35ba0b9c011150e021c5668ebd0a2e0a445a1883f14ca05ca148c0c100222a1c13a8b3d010e2b34570922b05f2174460c8aac84eb021c78a8acc82e70a3c8648aac8157021c56680ab1e2a2cf2055c087159a05cc2288463010e2b3413a91af02e63f5458b845113ae2d0c35e82910f020e6479f8d1701ae02ac580828f149d0a460439371159909d60438acd0f0e4dc20b9cd6b05222cbc0438acd08a22c942d38fcf02e60a445978b250b4e03045708641010e)))) (q (q (ReplayFast.packedGroup 6 0x16052804b1dfa087c0cc8f0503b619ac0c081911c56056c754892d105e205c0028eff093a042c0ca8112800b060471581db014a19ac10f81911d5224b441687f1105e205c10a81991e0a17b40b880050141012e052804b043f03c43ec404b814a012c78286e31c5606640ed866b199a31f4781868b1d52087c49646e380961b8a3efc245043f087c417404b8fbe38ac0258839108b39c4052866b0a12368c3f488311ac605fc754483983023332025c1ef1d52012c0ed80a50cd602843fa881b9062126c12247df814a012c0ed866b01421fd4418892d0fb3097475446e99b4603bc8e746e383063c1235cc1230022332232bc35501d51746384851c89c3020c66644d78a7e3642260c86f1026135c00b817088b32114780443f81fe14e47808553233d0ee607f803f23a10ede0bf8e2a810b03fc042437ba8361fb44479126863b064466642fd80f606b2167d1671999079601380011116101c1aa80eb0af21b8c78540a583ca029210fc7e721d63c22052c0a5202a33ec78241e5814a4f520b0cf090be613fc3a1412780223302085c06322c6025c092911b093a042c32381f522b653d2085c06322c6004482f40a5826e16f40528f0302163c140b08eff043e38ac12382cf199a049c24e82fd02b606b45068235032a180c448886710261fa46b08da303c906562f4819485fb058477f8127093a0294781810b1e0a19b40cad1971e0d049e1678ccd014a3c0c0858f0502c23bfc77e927f032a506c3f6888f192e049a167c0a51e06042c782824703223aa4339901515f5087e0858f05014a3c0c10f82478a1a3c2210fc10b1e0a029478181611dfe091c783866d02b640ac10f4247a33249fc81c421f9e023c1c6c18af51b2a51320b0c10b1e0a029478184f5026e1d0c2f285ed1e0e38ac0b0817f046246cc754867314c6258481f8ab683bf322402582ce83a319cc75441958ce619b475490491e0d042e0528f030ba63bf408585bd03323334022941b0fca20d46f384b71dfe125c093d02b1e01042e282819919990296052810b1dfe4654093412d865e0f72093cbc9185e1e2c3c991da821702943ab8f05024e3bf493f810a822313f408841278986029478281050059044e6b08e708223282c6d140a5832a0294754410b85723bfc27787430bda17947158f070462452a082c4fb1e1103b62f68742814b16f40cc85d3199a3bf432680f7008a01fc3f288351bce12dc77f84930571028e3f288351bcd01de07a8cbd014100362818f088013062471540038ab2155c78590251e0d000600680091e0e000c75484e11e0619c42ab87d901da02342c58889110e22343f8883100ee091c0508001009200fc01e8ecf199a0b9c77c837b014901de03b8de300063aa408280d303b6077c22c407789c23c0c0048f0700063aa433885570fb203b402381e31d820282001c0091e0e000c06b80d301aa35fc0888d911df2044c6f181271046028c193832b00ee3bc4738821f05120c740f0811d22f5028e09387f301a6035406b8d7f1b22042c666803f01da028a093c0d301aa035c6bf8d91021623e46664113820a0024783881b1ce2087c06980d501ae35fc6c8808d0216333401f81111df2138478180091e0e155c3ec859105f9041600480030f26184487b812703b6138478180091e0e155c00180d30262074477d843f044a3bc40898d910206041c0828ccd1df23aa46ec867108ee20c441c41138006049c0ed8efb0262034c0e8843f1de20024783822509c23c0c2ab80ed02263be40868ccd00d623e48bc41138006049c0ed813101a6074421f8ef101223bec1b280091e0e08942708f0301da0edc666810b1d5219c40968112876f138478180091e0e155c3ec803f2911049e2708f0300123c1c3ec81271b220edc754810b199a0ee43368f050982062471586572906174473846578916208a2e8c1111df2042c66687d900ee31ba260c0091e0e089477d43b9876e3aa40938d9100121ae478343b780123c1c10c84e11e0619c40768245025b0024783821909c23c0c33885571056226c32b412789c23c0c0048f070aae1f640818107020a333477c8ea900d63bec23b82470dd220aa004c7d909c23c0c0938ea90936002477e83b7199a38ec02287e50fe204b464090dd1b22041c77c84771df504b600680091dfa1f642708127076e333471d87e310f60ee475480031e06034c0ef812d1ce23c0409881d30c2214da1dbc3b90012049c754800301a6040c6c883b703be078c7388de3026247fc0e9805502d6066493f43b983b6002477e84e11e060ee46668c7d00190ee60ed83b780123bf40938ea90936138478180ed021a040c77c8d9119021fd4418914f1df500260048089199909fe77c8ea91df6123c502412d83c61742067ce091ce100260938ea9019e38ac10a807b00d6000c2708f0301da466477f85550fbe041c77c889f0fce3b747788289025a024c0478f011ce204c4004412d9df601ec0938ea923323bfc3ef81071df21384781855500d63ddc3f188e0819f01ec03581271d52000c3ec84e11e0603b4069812d02fa3bec1e080cf1bc601048cc807f1dfe1f8c2aa87df020e002477c8f0101263dda067c00301a604b40be83b71df6049c75487d9019e018c0c18eeb1e0a09fc0ed8cc1098200b213fc21709c2327c7814127824e3bf406780d701aa) (q (ReplayFast.packedGroup 6 0x47838d1b043201543fe935f06aa38ac11690bc82db00147798de282c300146f181dd023a3c148bf8122825300146f18535024f26046c841258002159c0028de3104644240928ef90ff609da092c21301463bea091c5311df9044e11a8005140102968ac8efe814703f48a7405b823617cc4cd848680373c0c0178eff1e1213dc3a1801b00aa198478340558bca17cc3938f0480373c0c2aa8f0909ee006c24f8f010946009c000929b0cd601543ad875d0ec63c2c77c836f05ce03ac12a8ea901fe1b2c27b855500521b442c5900d28f1015600d849f1e12009c3358f03160a18fc4b78d390b12152c0cf83991c7e223441d8ea9042220c40ed80ff0489006e78480590cd63c0c26586b7003601542c4888b114a1c1a02ac63f1e12009c0008f030eba1d8c7858ef906de0f7c075401b8c7e3c240138f0300022f2407480e700aa2c143ae87631e163be42b985790402006c1d4405581ce18fc013876f12de34e40cf88ee805f00bc24e9219120a138a01fc0051bc608c4115822f1c563aa473881dd125900be81591e4800b0004052800500b600bc77e80a31dfe01547158123024a3c0c0938181199a044c01f8d910aae154c04a896319923c1c780817f094a0a8c46f41278c7a179a092c0a31dfe15a427180a31dfe00bc02d8005014a129c943816080ab028c77f802f1dfa016c7828055006e049473881270252333402284e10fc6204c0ca8d608253015409480a31dfe029402d81910d2615d48d8412980aa00dc05182b91dfd049e0178efd00b604460768f0480ab00bc77e805b1e0a0154076c5071e1101560b680a31dfe00bc02d8005014a2f240768111199a0154008816b0c7a175c3c5879323b61a4c2ba88ae8223016c17e40ed805e3bf402d8005014a00045e480ed1e0e08ac34386811e0606446668113007e36442ac89631e1628f48c48ba519ae29a437340ed81da39c402d8f05014a19ac2f48f5b103a40c444c87e90c0616f418e8005014a00046d18d9112c628f466440ed81da3c1c02d8f050bd21d0a076c16d005e016c00280a5045e31b4627883d1e024a1c30880ed035a01543f540ed805e3bf4052866b0d0e06447818e49199902ae02287b2814700bc77e805b1e0a0014052866b09de02ac2de863d0bae04a40518e2b0bda51ec448886f10261584a1f8d611e0e159478040a3815600bc02d85bd1dfa3c14277817f1d520604666804501ee028c03f40ab800a02ac6c880ed0d7238aa076c05b1e0a00bc77e84ef01d902ae02d8f05005e3bf427781fd014a00bc04e863f0a9a016c782802f1dfa13bc0028181199a368c3f1886f1b423c1ca1c8844805f016c78280a50cd600040178eff00e2049c781853f1b2202340b88f010ab607bc1018ccd1b4603bc08887e30fd217942f688311e0e38ac2b5868704623aa46b18e71012e03ac1aa80ab1df5080e0f7802f1dfe016c782818103fb03b471541ef805e3bfc02d8183820a3c120b8c1270a623c0a093c02f1dfe016c782855509ea05c444588870fce049c78085391b22368c6668181032238ac75485ed042a13020b8c02f1dfe016c78284f50aaa02943358171199a03ec2c54171805e3bfc02d8f0503223dc4754416180223962093c05b1e0a13d4052866b21961f9ca1f85ed0c4638ac666817f1b463aa421f8d90805f016c782849d005e33340c08e2b032a46547818063848e1d0a017c02f232a3c0a017c0631b2200bc089c05b1e0a143c6d187ed111e1fa441887e50fe203bc00280a50cd6162c2ab85590aa63c1c7858f0118da026c2948e711df2358c0018ea880c7001429f8f03005e016c7828127228e091c016402f893a018c02d8f05000a02940008035005e046409181251c5639c410d81131b22258c29f819502e220744478161199a06448408693099650448d341618a7e3c0c02d8f05014a19ac07d850f0095044e24e81231c560494738821b0232016c78280a50cd606540b88817206220bc3f48d631d52064466685d51b45016e052811300b618fc538405b800202940028199199a2f244b181611d9e010c02d8f030d161a0c29a89d31d523c1c7808347068603dc10c855d01263be477883572225016e052863f022615ec02d85d31a49016e2bd80a50c7e044c692816100b6044c24e909b243105860528001000a18fc4b1811f97924622089c0a5033233343358eff02263c0c1f2855501f6162c167888a82273bfc0528199199a1a0c783818302c238aa01fc0a50cd60dea002c03f02263bf40028d9103fa3aa40fa8e71042602940ed866b023e333407b87de823f00146c881f51ce2080c0ed80a503323c140c08e2b023e19ac5e485351e02402478386130bd2157432a4113800a364429f803f800a36440fe80a50c8200fc66681990d2900fe0028d9103fa3aa40fa8e710426029433581db1e0603fc122882f0fce00fc88c404b8a72116201fcf030a223c22002c0a503b6012c77e8005199a044c754803f1e0607bc1dc403f807e39c40fb81131d520014666804b1dfa02945e4821f13a63c1210fc0ef03b619ac8ca8eff09fa368c40d87e8807f044c7548005199a00fc07780a503b619ac8d68d6283df4cf48cc83e4822700140258efd03b602940f78e71076e086c08586870d163c1c7828f5b102a2084a4186130a623c02085cccd1e063c2401f85110dd1) (ReplayFast.packedGroup 6 0x3c140098d9103b6145c06485391dfa14040028de3009e20ec3368557036202ec05c80ff02023aa477c8185067a434c7158ef11d9e17a413983770b5a1872064cccd01f606da052c0130a6a3642009cf05000a378c04e804700263aa407881e3014a005478380c91ce214c477e85c301de38ac792866b095103be31381ac8193004c75480a51e0e00146f181e3002a3c14089823100b6202c0b0405b905e0492009cf05000a378c02d8ccd01de004c73881e11012048c00a401380b6145c0e88f070c4e407c28b805b03a23c1c3138ccd1e0a40ac77f84fd0ae203bc781801503b650e480e80131c55016e8158f051dfe032477e85311e0613d402d40c99dfe3c140c28e2b0bda00146f185c309de077c7848eff092a00146f185c300e208d4023808d0002046c2f681ef1e0e08ac10f938309b6032415a8421231a2e941d88ef104e60f3210fc5c310ea219c33c860283df51248198da080b73bfc78280051bc63c0c00a80f503c239c40c28e2b00262174783866d00b5004e2f68555000a378c000866b00b63c1c2a883550026088477d405b8aaa088c02d40a5800a378c78280f10432078c3378015048a14c44178efd2196368405241d1999a03bc0dbc1b71e0106e63368f010ade3bfc2f28604836f3c140db8f030cda33342878557000a378c020937c819f00146f18229045a033c75441b79e0a33340db8567000a378c02080010a6a14c46c88efd0a1201fc37487e303b6078c0f0885b10263aa47389449184e3344715835508ea481477d8431044a11ba0dbcf05000a378c66680410cd614c477e85090b8601fc3f488670c0d042e78481b7199a042c17941b78cd60c9c00a809d000a378c00081b90dea0bbc1b58597075211d413481b6837306e494d8f0905ce3be43b88f0b0ebe19ac77d89310fb2289a0dccf09004e19ac00a80051bc600042b681b905ce3be41958ef106e603ac12a8efb1d5211dc12541b98ada19ac193809d000a378c00086f505de1fec034825508ea06de1258ea88217005400b80a789fe027e8ca8efe80ef027c03b8f08813f3b3c1978ef9013a1bd400a80050002165c1b583270a620ea400893c113e2497413493f3271501de0028de3008e005c7678f0b00ee3be400a809d014e1bd41b583271d9e2f2404f8327002227c491a8ee8814f00146f18047002e3b3c78580771df200545e480a707320e4408589e506c6027c77840a7802a00146f18047002e3b3c78580771df2341c2988eff056a3c04a3c921d014d042e00a8ecf000a378c0238bc907320e444f2809f1de200b435b884b0a624c2204fc6470f821144298943a80ef0cbc1ae875f19e5005e10f8ccd05ce3be400b8f0b0ebe1dc45824017843e33341738ef901e600146f18047238a00542b6821f199a0b9c77c80f3004e023400b802d1ace14c425f812b1e0238ac03684e31df63bfc1ad82212909005e00b82ad0059005e0028de31ce2207c00a856d043e33341738ef901e60044032828f008e02843f9880b114a321c2de8077002e30da03bc0051bc6011c738811d0fe6202c0a287f510620054000859f0cd6358c7549013030a439436a81b6802f1adc3ad8706802b042c00a80051bc6005c08d8e2b03723c0c78482e71df21d8c582818d0a1a3c1200ac0051bc6005c08d8e2b03723c0c04e80011d9e0bcc00a83270dea0cbc77c836b075211d40028de3031a06147828ea90ce6092a00acf0905e63b3c0028de3002e046c71580151e0603d4023809f0fe620dc44a829902760634782850d030a07443034017802e40ac7818eff0aaa07bc7828017054603d40028de3008e000405080770fe61fe4865880b111e051c2c58f710cda17ec7548f0709ba15447848763056a0dbc77c42a389ea080e8158efe802f07bc7828f0301ea00146f1804701421fcc4058147048e005c0028de3008e3c0c7828f0101ea02843fc888f0aa602742c5866d0bf63c1c9d98eff093a469c3dc9323153107be78180f5000a378c02381ef1b8233320f7c5f9002e12c478180051bc6067c754818d1c5607bc1018efe843b00146f180470142087477d420381ea011c0508c6b0fe6205ca0e85ef0b8907be00b819f1d52063471582151e0600146f191991e0e19c406140179e063bf40068f031dfa32043f9880b18fa33340028de3008e027400b8f05040605140f78eff205615220f7cc810fe621a486587ef011a01c40f784950e1a12e43e782778526316a101c0051bc6046c393401799021fcc40580f50b8645fc00b8a38837306e4782875b1e0600146f1804704063c042a9824700ed080e8158202843f00146f180470dd1080e0dc8f050eb63c0c0028de3008e3bfc27a855500ed07be2aa81ee8373042c3ad8f0301ea00146f1804703723bfc8158f010aa602843fc888f0b1e3c0c0fe8f070ce208060cf8ea883fb0a1c8d241ef89da01da0dccf030f623c0c2aa875b000a378c0238076835b365445681d8830300146f181e3008e38ac08d821502e2060440581470b7a260406187ef0cd617ec43d8f050c1e43fc6dd8eff125e37720c0c0051bc61fcc4c04171800a378ca0e8b7b102904a628b85310a6a04a477e8d910fe61fd43f8808d01e2205c41881811ce245640b84181800a378c08e8d6303723f946b0872682e305c41178627137905fea0e8e2a82e33bfc03880051bc6))) (q (ReplayFast.packedGroup 6 0x6a05cc0a5002a364478180ff001e1cdc03d80031e02002477f84990ab601c411a8093017239c411780ef0af23c2c07a8ef90da63c24a3c90cb03c903d61ae8a7c81df025407f80031e0212642ad80710126000433480eb0c220d54a7e87fc817306340028de31c56046c02c80031e02156c038854301723bec13f8ca122063bc205cc1b11e06004403d80031e0212642ad80710126001496a820908a203bc78580b90ac60d541b1943b1de103be0028de31c56046c001800117923bec6508ef10f8600b41b98ba51c960cfca4089ab0cce42c205cc0031e02126403880931e161b4c6208ef8802b00146f181e300290296007818d005f38ac0018f01000a378c29f8d9101e203ba007c0031e02002477f84990ab63bf401784d9014a02e400780f701fa3be463b86d2801f02e42b580031e02002477f855b09323bf4007882d102a1f940028de3009e01c4049800100fe333439b87fd06aa0634715811b02de03d404a80eb045e3bec738846721b503d605c80051bc63bf402780031e02002477f8499001e1f9403f8ccd031a38ac6c880ef83c602ee10e81808173000c78080091dfe156c24c8efd001e22243f2802f09b201c411a80931e0638ec07f9467199a1eac3ad86d1000a378c02780031e020d543988f0b0af21d64384802d0d6e4dea052c0030d064792017c0031e02002477f849910e2003e41a80051bc6013c0074013906a003e42084b8801346942ba84e30002001400787d5005e0022007c5750d0607f42cf4009925e183a001d02b001236440018ea9000a378c0f1801500263bf4027800f0252333498b86e880130024101408580d638ac010c18d199900260018ea90a6a3c0c0028de300263bf40048e71011e047410981dd0042021400083551df60da41b2835b1e163be438d833d247e0c7a042c0051bc6000c75480091ce20774109811d011e14d4781853b00263bf4631820908a2008477d836906ca3c2c38d8800804313b42aa849500e203fc02788a9219e44b4851880710ca432c0a284b904ee1c32004c53b179200240fc87c08013029400080090c4e31b47598021039202da004c5351e06004c77e84ed0aaa000c75480ff1e0e19c42c5888b010a432c0048ccc814b14d478180131dfa13b42aa80031d5203fc0028de30ae2148c78380a5043219c4122858b03b607744438e710ac2365471540a58406004c77e882f0fce506c66690cb1e0e002602a8c88800702946c8853500263bf4007809b00023c0c05c8ccd00d603eca0d87e3103e02ec0048eff0ade129478481891c56000c0758551184e08447838e7125d23bec2ab8f8906d20d942358f0b0e3606ec064c6110a5d000e04d800f1e0602e40048eff0ade062471580131dfa3334a0d87e701ca3c0c66680fb00d6000477d822105ea000c3fd91791de1002600780090aaa003c05d80131dfa02e4666941b0fc6204c3f380fb00d600042438f070d0a12a42a88e7106aa023c10d90ce817700146f1811b001102e60cf800e814b004c007819f014a40ac98b40a5800a003c0098de3014a39c40f0819f199a3bf402786e8814b004c77e800f000a378c0c48e2b02360b14783902b1dfe346c24385f3103a21e48da805b89e23c2200cc4870be6207443c91b48027003c0028de30a7236448158eff0a623c0c00a80f503c607847548e71033e33341f28ff10fc606247158561058a3c1a007c0131b22016c00c8f07001e39c478280051bc614d429c8f031dfa140433685c30c0e00146f1811d1126224484a881322fe51240ee8e2b030a3aa202dc0191e0e004c6c885170192029200cc0131b2214e400c80051bc63b3c7828efd0b86375c78486cf202a1afc58a40198026364400c853b023d00660028de31e0a004c6c885391dfa170c02785351e0614046eb800f1ce2047400080b9016e076c8bf805b100e203c408880d1d52438440f885910da1fa42a884bb096e506c1aa86b70032333405d82e709ca3be47788f0902020c143b1847b071102ee00280131b2214e46eb8efd0002378c0078e71023a14d478180b9016e076c782917f009e14042e1881110da12ec76786bf1e1102e60028de31e0a170c027850100a601746668ecf28361f9441a90950976253414a8a3480b700146f18f05001e39c408e917f1016084c4308f0300b608c408940a58a6a3c0a01ec1851999003e0098d910002003c7838627045e00f40ed8c6d03aa008401b8131016e49146ae403d814a3c0c78280131b22003c78385710c4e14e477e8501000a378c2e1804f045e000404d80eb007a38ac08d917f100e2044870886f10da511477f8e15096e006405c8eb303e23aa433991b681731c241aa843106320c24778403d801e3c1c0098d9128724cec0098d91001e3c1ca1c81f11d5207e431381d90a723bf404d80a51e063c14029803d1066357201ec501000a378c2e1804f0926129425b8eff10d2222c7b8400f814a3c0c0098d911e0a00146f1866d017202ec0f88ea9043203fc122882f102e5124715822d001e14e477e400f81fe19b410c8245105e2254405882b0136145c0028de3000214048bf800b001e06e432b803c817702e40098d91014a3c0c78280051bc614e477e8dd70b86140450440b9802636440528f031e0a19b42ab80051bc614e477e85c30a0202e42c5888b112a181a05cc0a51e06) (q (ReplayFast.packedGroup 6 0x2410c80031e0200146f180531dfe006c203809f102e00ca029c07700a5027e00780051bc6002c77e804f001208640018f010036101c86587e70149015602980031e02002c77e8497000a378c004855d013e364403b8eff29fa0152052c07f287e012c6664077800600045e48076813f125c4c08aa90a3501de15c84a7004a00dc2a087c103f222cc91780b680ab003c0018f010012157410c809300e2006c3fe405380063c040058efd092e00240028de31ce2184c6cd8829110a217a019d317031a01540bf401b802e002c77e80031e0200242ae80051bc603dc666818d1c563c2408d84f10031005e0018f0100163bf400480051bc63c1400b8e71003600cc0768742806708b432480031792179493e8eff0ad20ae427484a7255226248b98470802f04740ee861322fe33f46cd400f80163bf4004864900063c040028de300020d540078017199a012c77f8569057213a401984a701d6014c782801b0bb61ee42e1822d1ce218cc3098b0a80a7005c666800f00963bfc15c803900063c045e4818d00a606046c88efb06b60d941b48ef92206357c78589d318ed014e00b8ccd0012063471580bf00063c040058efd092e00146f181dd17aa220442f404b80aa002200bc00b1dfa1934005807b06aa001477e8009046a00040258eff0ad20ae401980eb002e0692025c0051bc6013c05f807f0fc60d540018f010aba0004266920d0ac21b4471585911df2005c025856d0eda05cc016404b856a3c2200bc0031e0208b4a2680ce801f002c77e800f199a19343a1400f801e38ac2c88ef906aa002c77e80051bc6005c08e8e71012e08b445c8eff0e8613bc0104017802e0d9477d4017801e38ac2c88ef90132005c01fcf0b005f0da477d4021831a3c1200bc0031e0200242ae80051bc6032c63b822d0cd639c40ee8c7a801f03141aa80031e02002c77e8497000a378c02780090aba0864049811b283a463440a887d001e33340b88d91128e09bc0018f0105ce3b3c1398ef1067a174418f400fa0621fa40b6400b805e002c0078ccd014e3c22007c09f031a3c14082800b8016003c78280171ce2025c01f822d0042000c78080090aba08640028de3000201ac02080f700fe1f8c3f4886f10f604bc4188355048a03ac2b685691e163bfc24c943f28f2192c399851e807f005c0018f010302135a00bc00f1e0a00240018f01000a378c08e86131c12366c6668823102e06347158487013d003e0058009043219bc007824501e2135a007c82d0fe214fc11a80050bf2378c004800b0cde06a46c88c7f001e081404b822d002e00146f18c7f00163b3c03b83b501963be2007c10b1419002e0028de303c6135a004cf070012000c780800b0ab63bfc2a98f03001e3c140028de323323bf42e191a505721ee42ed8aec8037001411a81a8801f3c148cc80ed1df9002e0048f0500163c1c007801b1df9003e0048f0501da002e0078f0b1df6085c0048f051e0e000c7808093000a378c000800b199a010407b87b301721f943f483650fe220c45d2804b007e08bc6c886731ce23c0c0ee88090a7e3bf2005c00f1e163bec0048f07046a001400080bb0016014c1b280a51749002e0048f051e0e00146f1806d001601c47158eff23323bf42e180aa81773c1c0048235000a03fc07880fd1e06364477c80950196029611881a880a73c1c0078f0b0af23bec10b80091e0a000c7808093000a378c00087fd100622a43f888591056012c6c8809500a602940ed81dd016e39c4193822f01d60dbc4298ef8814b085c0018f01012622a4415909f0146463c3358ef918ee3c0a025c217000a378c0f1801518fe028c12183271df211d4034400f9df6085c78380031e02024c0028de30e520da40258efd001e364402380f103c6029405c91991dfe01c424c856324461b4c41580a31df102e603580b8814b012c77e80091e0a3c1c00dd199020a3bfa007c04b1dfa0024783801b001e029205cd0ad0f65006e0258efd1df60da40048f051e0e466477f80710036029629f8f028037000c780809301fe19cc00d948c8097002478280051bc6170c025806d001638ac05280ab80063c0424b80051bc6013c25b886510d621ec406851b028e18440ed81dd1b2a39c2052c0090221012e0048f0501da000c780809300123c1477d821706d2012c66680051bc6170c25880a501fe03c407e8f031b223be478482e70a823b3c36785df15d102960018f010126085c1b48497000a378c2e1804f219e21a425b404b80d6142407b90ad0155005e00b8f088037223c025400f9e0a140427a8efd23323bfa004cf0700123bfc007801b0f623c0a02dcc791eee214200dc00f1e0e002477f801b00b63bf200dcf07001e000c78080091dfe00146f1853f1b2203c40f1801b031a02ec715401b8d2e3332007cf07000a378c007801b199a010407b807f0fca1fc4052853f024d02960028de31e0e006c666804101ee01fc3f6888f0fc6207c40980031e02002477f855b00e2024c78180151b2202e4715811b042a05bc45480a5045e39c477d846b221102e678380151b223c0c0048eff000a378c00d8ccd008203dc03f87e30fda223c118849b014b02540018f010ab6126443784d900e2024c00088a906aa03ac2bc8f0b0e62163200dc00f0002016405280151b22006c05c81db016e079c016401b8c12) (ReplayFast.packedGroup 6 0x194c6a48d6680ef012c02a82a11a6e01dc3c98625089101de6d98055056618e49f78db700ee359a02ac04b0c7201543cc8d2b0d963ef43c787910f121aa469b93ef05a601de0e7844880ab01543eb8076803f18e400f407780aa012c31c8077014a48b44fe8e812286007e00f8e651f6d02960e38083282d027e72f8aaa810b1e3422440838f7a1e1c22340778c7201fc19d85230136018e333922d0649015631c80550a5601dc031407f8f3a4e8203bc43d0c4e1f043ce833a80c7012c02a852b1a6e0c5414582890a4e026431c80631d8e199c8a1876f0f86110c3de879480c733bc19d87852741017e33a8a0c80ab18e402a90f50f824d2421d843d0c5e3a4c3c585b10b6e017c37c854d0b2e166c62a88a709960164031405f8c72012c02a90f50f8210f43178e930b7216c422693491076332402f88e70b2e3154031c063174a08c49cc860f034d018e7b18e9280bf041c2cd877680ab026431c87850f7a1e1c3c0921300aa017c37c40558f0a18e490987810f0e1ef404c805500bf3cfc8a140558f0a4a2c02586392256239a025c639089e012c02a81cd1e460fdc1cf839900be0d4c1a580af06162e948a1877280bf015431c844f0f823c8c1fb839f039a017c185834106fd017e3c38ce880ab012c22786390c4e1f043c393848097012c31c862b0f0a014e31c922e80970b1c008833a808309ac12b9415120a03aa01fc3a3091d00f61618aa080670ab4188402f8d8e0a0a010c5991c85006e12684c30c8618240af875720d600666fb80b71bfa27ea00bc5312395005650a84d51421004e323845d016a08346bb400f8072009415d400d873a115476693390f5e460444b945104561024541400ba7322c3a004c63b01bd00164e189a4800700248de8af08003000c0008efd001219346664003800a378c0048ccd0082020c0018f0100023bf424b80051bc60024666804100261f92000c001093a138c78b9219000215d49a2400980020024754800d1e06003c782800b093a0614715819500c5002e005800f80120802006c0091d52067c0009195001700146f18f051dfa170c78490150a0e375c576400180123aa400581851dfe333434b80051bc6010400080031e02297c77f400180123aa400582291dfe000c0028001001e005c78285e51e0e006c136800d1e06407c93990150e0a00540bc89611a9e4ab484b401580123aa4114800326c649f4749400d9dfe005c782800b00123aa40c28ccd09fa00146f180410452178c2f580031e0212642ad8071012603ec00c807f0bf61f8c3f2886f212a51e400a817d02321f3c0068148802b3bfc00b8f0500160024754800f0036061466684fd000a378c02080fb00fe1f8c3f287f110f6179478380151dfa0004114826d179205e40108d910a86017c81b89e880430024754800b04523bfc0018f01000a378c83a8e7128fa36ea00dceff002e3c142f28f0700123aa400580031e02156c33586871e0613d401e8019800a378c0208ca6802f002475481890015003e0048ea9001606240048ea904ba0024754800b0452003c9569362801f3c1480a8384801b1a841d8877e80173bfc0048ea91c56002c00685ed033e3c12006c00b1c56000c7808eff001a50fc0048ea9033e060a006c0051bc621d481894e51df5002e7158eff00063c040028de3199a010400686af001650fa006c00d199a38ac77f85f30bda3c1c782869700123aa4342822b000a378c02080031e023bfc24c855b002e3c0c07d807f0fc61fb4437887b111e51e46dd851d001e163200bceff00123aa40018f01203e184429f8dbb1b22122c43f400d800a378c66680411c56046c0018f011dfe156c0048ea91dfa4c5c00c800d1e0e17b47828685002a3c0c80f86111b7621fc3f38082802b0024754822b00063c042ad941b01f61f8c3f6920d10f6223ca2a853728ce003e395861120863c2a006c04f236a002e43a887920621fb405e935e8013002c0048f030ce2192411a800d00da01ac7158ccd031a3c14349824712e90036004800b1e0619c407f80031e02157410c8093000a378c0078f59219e427c3ee881703b60774738800d1dfe00841f28e2b00964e92006c00b002a36440068efd0002150c02f80b71e06000c0048649093a006c71580171e16461c3b080e71df247d415f83471add006e000800b002a36440068efd00be02dc6ca891f2409003e0068efd001e38ac00d8021211e00fa010c00b1e063bfc01783e509ea0082017c0031e0212643f390cb00163c0c07f80051bc63114025932f1999006e00580151b22003477e805f012a0024781867101fe086432480031e0200146f18001105e222c12282492036076c0ee837d016e150c7388ef9067a0d140958d950a8e4e24315400f801600546c8800d1dfa0024781867101fe08640078ef9005e3c2c00b8817105e091412481db057e0d9423c4017800a378c08d800d1dfa005c004400f800a378c08d800d1dfa00240058f030ce203fc0018f010aba086404986591e16003c2c7888b102e005e243908f1dfd003e0058774801b002c0048f030ce2000c780855d043200146f18497001a004402784b101fe162c445888d10d220c425b824502824794531400b802e003c004821900063c040028de300aa002c6c880f11302030c3f987ef0c96205c097941d0109002e00b800f0016))))) (q (q (q (ReplayFast.packedGroup 6 0x24d42278181245d060e02981190102060c91889448307014c04587970102113c9178181246224aa0c0cfd90c3e4ce2029c00901160464467879700a504660048119002230c446341198232004402a8c3101ed0466918811882ff004448741198102004408c408b832a02044b5800911d2023c04681eb246204dc4df9321132a27540c1400981160024480817f010225ac04680910e2601844f04009811606040c28009034e27620c2c08b0309069e04581db06ce05fc91c89c70f324b6a0c2c18513650606045818112a90616045818482ff022c4df81a7011605fc4a0818118ae25520c0c08b002230c4492417f8116060c045817f1202022c04980910302276491591eb138d06060458c3112aa0eb447f8009138e26cc868861b0f463c4c4f092971b0a0f3c2d085a5096204dca51899482ff022c047809103020c9c35e808b219238b41479235138d022e04091a1086e022a08ccc311211022e680817f023238dc6f287a70f2e023c04881a920c239ec0db81ad011506de048808f1cf6212400887410e2e07fc87c8e551cee11dc4a2923d1211022e0088729011e0244424808b036e199c0ff80ad1caa03ac697855f06de186c85d8e6f1cee39f423b86d90e22259a0dbd0c7079240a20d6c41b1cf106a63d390530e3641820bfc1190952340208ccde502321e9c0088797011e024c048906102fe39fc74890531c9631343a0827d03fe43e47358e5d1d0611dc4788909052a34844af417f9bca04643cb81f903f61f0208cc7a70f2e024c04680911b3e35f48298d0120c21a246268c3e8103046449b81830102112c0bf40818102046404780930f82447c31e89b324522652040c79b0f7a265404088e90232023c049808d13aa48a449289b30f3a447a040c11901020de40468091072a0ccc48041959366061604780930c3a169c4d34119830a04640ca81a79366024c7f289a6832b0044045842d032a24448828c3112950656948860b0313023c04992291fca260a0c2c119011e024c4d6899d0b4e18720c1c0111249060691e8954823300443da8925023205fe6188954823300442258c5302fe23a40e3928b285249640e084450f8e2e9408c871b073505fe492808f011a529c4ea899482fb18e481b4175a462231a0b9ce0b01ed05c66308a5482df026c215416da1ca2afa0b2cb890f81058e2ef80591d5500668358dcb0031058613385991ae900663218757049a130c0af927f003105663d7844f1fb24a7c99c822f09561f1a0a5c011151505262d88c5d0a7218c20a3d49d144105164d787c6825f43a40ee903e8147085c051412b8c8a0592094c4510295033e44e80ce824f227463241258c7224e2091c29d0599047e1818c3a8233098c1274111865e07b2085cad5070228ea044d4cb246900fe0b18089007e094c4d740f7a7322a0207ac5b118ba320c48681f528d503be14a8f0c81db313ca7540df95ca2cec6338a26819f190c15b40c5a7322b2203bc271046e12c409b927080ab489c02a80ed0c1a1cea02ac10b01da4fd4062805501ca037a02ac10b01da4fd498c80772632042c07693f5019618d439d8dc301ea033c32f811926ae1e2c3c087af0c5651a493e8111005a00a407781a3141e16644e985310abe03dc1c5808705e2015422780c109aa0a3c9838b22822303bc0d194b1022104663c49356822728bc8668a328223166407bc0cb0e520aa42af853105e20e4c364828f005a00a407b8055260e135459140ef834a043c154855f0a621b2401680291c7a03ba085c65f0f95041e525872b149903d6507865f0f9603b49fa86350cbe164c008873b020e0664a52920701be0dd4304819b01e9041e076873b27ea4d5c3c5878128d207dc4e9410596d203ee60d84f3181d03d645f82ec81db37bc67580ed2632197c31a8d010f921f2c3c587290c5651a428b927d044e099c154855f01ea03ec01480871c7a503c95f870e81f714c434590bb033a3eea07bcb4714962cfc0ba8ae281eb197c68087cb0f921e2ca34822726320aa431a862b0abe49f4346802d005203bc0d08e3c81df021ca078ab11a3a2a7a076c65f0c6a03b44e5862a81db197c3e580610ae603b43ac826704aa0b2a076c1e726ae1e2ca3487890f1a0dd403088d90022033c98c865f0c6a149c8ef81f308be352407780ed0a62455c36640ef9ab6448c36640eda632197c31a9019098e151c1508f5c819f09a432f87cb019e31ca06fc65f141e336c3ac40cfa7ea197c98c876d019621cc50780c6818b197491040bf91f62a2a05ecea703d9027e04f8a2e8177012c8e440b991da07a2057cb0309aa2c9a055c6cf0d921a9c8ab40a58022299a042d37f0d95020e31e8dea80ff0efc1dd40778b3a26ba030c0610b2e4fd431f940919b6399c89c91fc80c7344452840618b2e0954133876f1cce26ba02fc6a70d9901767b78e8d1d723cdc7ab87f71b5d015e15a8f308097012c00f40559eca3c6c7268ec91f4622d4699404b8c72071c228804a803f34ac00f404b9b8a1f0200fc0a500c63b1c02a804b0c7201fc03b800f1aba029c0419349010a27dc140806100ba019402b9397003e3fb431c854f0af60564324902b0c1e33ec229867b00bd029e13e8d3680c702940258077003e18e4740859500c5029602a804b0c7201fc03b800f06763cf47408d8b14e6153203bc63900ee) (q (ReplayFast.packedGroup 6 0x8b436586c92506029a127c701049e2c8459c84d51961093e12783ef164d093e1f78b191be22cc2116cb3b1652178459941f98f4e1eb4043822903f208b4307841d03ca2ca45998b05167613543c4864b1fca145c08c8fc8845b07e43d3933703061eb404387af045a2ac45948ee3168108b611687a7266e08a43c4873f005a1c7c28b8263049e389459a42639c4a2c8a127cfe51c4a2cb2116c7a70f5a021c0058b091616178401641f98f4e4cdc0c187ad010e08a43d7879f03f22a741d6822d252e2c52116c00b16122c2c325875b0c1e2bb48fd841d0b063f2470e8fc483f31d6c3d3933703061eb404387af0f3e07e454f8d89164608b467f8a14845b1e9c8f58d3f01622b620fcc7a7266e060c3d6808704521ebc3cf824f03f22cb459a864b19da349c51041f983f21e9c3d782290f5a021c0c19337045a098c1338ced142d099e325938f152a33fc50842639a7e369c0d48a4315b61c047a7422d8f5a10743d3860f010e08a457d870120b107e63cf87a70f5e08a43d6808703064cdc12781f9154a2cd48f5822c83f31e7c3d387af04521eb40438183266e093c0fc8b2d0352095e6aa91ca83f31e9c3d6808704520044325938f04ae472c8f584b103f1095e3d38d8d046a3a240b392652539093e34c8d4b209a06a4258824f04a6192c6768d8913fe3d4c75e4253a27e2a92127c24f1e3e2912127c6fd19da1ea46d389ea84971e243c593db0f86496a0c1c7a7002229b453a82290f12092c0c18a84849700443d38a6d0f5a021c1148a670dfe1de2124c4d114a9091e8b682459c82299a121cb27190a4a6201ec03d155d08ce54f893b13fd08b667f8a1a84531e9c67d422785ba43ba111c3171c35087e5a091d325290876565829514a9086e275836c84273cec957910c835f485c0d7420d8c7e1ebc3488661108d082e1059359041d080e79487c8840325dc569807527e60e3c3c68cc3145a3d0a0ffd4150f5a39d47a841fd885207f466193f283fb10a486c8ad2807f10a4143803f24d1044608883d283f71e8421141f99422299c67a8aec83ef024c11789ba83eb3b1c3e241f38c022c2a055d39915ad007e0f280dd002201840938087003e2a745288aaf0d3a0a3454f85a320e6457403186bd151d007e00f81f309621b243c481eb0d9e0a3c00881e500c232ec69b90c901ee45b452e892714ea02ac2d18d990766295435e91e713f238fc6598c66803f049c00881e500c2029c5368a3f16321b2c1d6869d1b321e241539337157e1af400f41f3824e079403081f903ee172c67a81f30d7a07ec0fa904d164d07ee8268a4083f300449c685c483ef1e2466741f58d3a41341538ac083e70eb450a8caf190907c61d6869d1b320a9c2d28ac2819b08bc22440a3842e0d6c0518831019903769df81e503e2345406e81f3267208c43d78db31f7a3bac20c840283e71ebc0f59181064907c603087af03ca109499c88c9110626bc025903a83df1db43e341eb8e9207aa0f6caa1219229ea0f5d2210edd079639f93ed0d4a1b24298876e837f0394074874b263505b67ee8ad6814f004453682ad051e01840538a13037e101435e816c814f029c1438087055a49a442b87290e7e0ce48c18b18814f01840088db30016265c6b382ad051e29b4143922d15da1c640f2914303d63e4405391e702d907ae0ed8a730af60a1c0438ad7147e07aca1a80a70f6e30f427d8c6683d70b643b6805683cb1ddc17382e50921016e3cc840c8013002402d41e18012427a0efc0091eed0486004812080df002403741d98012428a0e8c0090fb9033600480cc839f00243ed41cd8012421a0e4c009211102c65208b2901622c8c094c0090d4a0e0423c89b1042e268c3a18129006e07243b58fdd01fe15fc39483690ffa50dc92e8cf90fe20be428b8b1d1fbe0ccc1478dd524c248a458441c98e861a943809235010e0a3c9f290c9153d04a61c086a5239648d414782a12262201419840b1965229044d88235070203bc14a8a1521ca0f4c19b8ac1026e0274228920f08a22ca4520838113522c8435e8647136208d409480b121aa055c39487690b061d0a0e0caa5153e17fc54a41bb8c021de20dcccc3273906de5958e8715b506b63a5838d0ee1035e53d8087163a2b0c99b8a3681ab035406b8ca483534e6457b41a796620656a59808683130a3c8a941859a7e00b20c1c5a31b5905fe0bf832d065e2f5a0bfcbb906562eea0bac43d046504663e1871e812715ac1ed40918896353a047c0551669023602a87af2672460489d8cd90e7a03aa045c3d31b0207b2040cdb914b5014e09b80128013002404580111efe0202004c08d00a6002408c923111ed002608c80110012023c0ba80f6811f022c2178119011a02440478f7f269641b4716800b0bf21e2467a8d9d136d0246918808c811f4efc49a408d8012023446593bf011502360048011118e014c46290c901260244147829511ba48d43658b0711c5014e0458f7f0022014c0478093011a2444914817e811b023408c8053123a261c0c4800a811b014c004808f0126235c91488d281030024040808f011a23440c2890882334684045405380a60024040801100aa244a029c1190102023c04680530306251422794a7030b27544ad418380a648c4045818300a601549878cff1d96002a0c1c11901161e5c02a8183018a) (ReplayFast.packedGroup 6 0x25243654183851e04a40398b0515aa3b9c57d83810e8605dc54a805526722bdc32485a707a64d4c30c4177825201cc5828ad502ee28ec7738afb075a2b1c5768609005a4324147851482ef00b41d68ac715da05dc57d860920d505de227807315aa04a4582823f079a0a3c23f831106f22c0ca088177069501ce0398a67030a28440c18aed028240fc9878ab903762a520c1c02d00e6299c0c1807314ce062455c81851bc209320c4c07314ce00b40dd8a95031243220ddc97f0121060e61a83711529004e1d783cf21ca04dc147801282ef37fc0434129a3da05dc016812915ee2a54008828703ca049c53380871606478c576417781ba00b2094c0a5005a04a431d91ed14763c8c14381e5024e11440438b03002e2ae40bac69d054d04a60948a95142200b467f812715d904a601691ed01b9047e08f93991631047e9cc801122da3214512811f1c0e1afc1e9411f802245b408f82431671047e9df801122da1adc08f81bb0059047e50c8cff1545031e170836c815f005c3a040218f3244ec02a80170d4a334c3e88261015a0084678821311450216350869f0536073a00bc017015e060c3d38011010a2a1453a8d4b14cd021600887a714ea095c5334017814e18fc05780c719a6047c3e187510ea6005c0eb8690802f02bc0638085002e468a042c0a70c7e02bc08f8753018e334c7a8897b03ce477c3c4871b246a36cc042913d1ea20c6c0ba81770075047e06380af24ba005c06380a703ce18fc05780610f4e047c5948a4102522b6413494090419047e06380af24ba145c3c4872105f2029c3d3818300aa1ebc08f8f55063231cc3e5864923ba2a8456d8fe91585047e05780c724ba149466980a7023e075e12a920a823f02bc063925d0a2e029c31f87a700aa4cdc3d6808703061a4432484630c2e06a2063c0af014e1e24063873f0e3e18fc2cb852527460f7c0a640c7818e1e9c3d68087005a13540148183014e01543c0863f1cc607e408f84b10bfa29ba08fc0551f6212cc5a08b2d148e047c82b934914422b2c0a081b51c1a075c750411f95be121408f41f98f4e060c3d68087005a00a406380a70c7e398c11987811fe613541b381411c1a066c7c040c78f4e029c02a93370f5a021c3d7879f153e362459140af845a08a40fc87a70f5e1eb404380af014e015499b81830f3e00b401480c71bba091411986830f96481c6394245953e2c9c7b38b22846717f482c40c7814e07e43d6822d018e09a4106422d83f2029c2cb8e670ede1f0c1f08cda84531e9c008916d030602bc54287ad048a021a0fcc7af015e029c02a87a7266e1eb404380110f3e1e040fc875b045229445428a5d017e343c7ee8a290c7e48bc1244229810e098c114813f155508a604382631b121bf4a07872b1b0a12c41ff41f98f4e1ebc3d680af014e060c3c0863f045207e49178ff306ce050498788da83f31e9c3d687af014e060c02a9337015e08a4043826303f2165c016822d09663802116caab164633fc2fe8a21240241c2114c0870022091c54241f9968205c65588e2d149902be053806100aa00443d387af0f5a021c99b80af168e2a2c9dc8ab0815f02bc0b887a70f5a021c0f38a411a3a28ea0b8c7a703ce292a057c0a70f4e1eb4043806100221ebc0578a51017e45b402a801123be07e452e8d3f089627e40b8932514a907e60088fdd0e02299a057c0a700aa1e9c3d680870f5e02bca078aa10e56477c0fc8a911fba1c0454a41f98f4e1ebc69f844b13fe259454740af875a029c02a87a7266e1eb4043822d014e18fc1d687a70f5a021c0c187af03f21cac58180af1cc61c041148ae325822b1c0608f15144908a602a87a71662477c03087ad1a7e031c2258a2503aa2a5c56741f98f4e1eb404380a700aa1e7c0fc81a916621c0426a8dbe83f3029c31f87ad1cc6477c02a87a7266e021c030879f03f21c0426a8fdd0dbe1a744ed8ae31a7e031c2258269085228940ea8acf036a123c10680cb1d4507e61d68d991605060e053805500221e9c3d787ad010e2c2c5368b09153a060c58c869d2105060e0c187a70f5e2a74008837114d9060e053805500221e9c3d787ad0f3e021c99b8a6d153a362458a40a784521e9c3d68087030607e41258233014e093c129825b1642347457d425b8f4e1eb4043872b04b61d0c2c183e884b71e9c3d689f3010d094e31c80870c1e2c0c6e180af0e023f2a127c0a703f2092c3d387ad010e002c58c83ef15d9029e11981f903061e9c3c48781049e002c58d80a70096418c58a8abf04a64c2c51f42538f4e1e040be83671c3e02aa127c1f9049608a43d38789049e2c9c82684b10d9211f459f424f830608cc0fc87a70f5a021c11487890f020eb46cc85a31652012c560824f1ffa096c14f424f849e168c82684b10d92171c01681411c822882127ca150e8633d425884b30d922c8a119c1f90c22060c3d382290f5e2a7401e87a70f5a021c34e87af153e168c3cf823328524574547422d9b322c9a053c0a70d9507e63d3933703061eb404387af03f208b41318267049e094a133d33714fe2a7a127c7a70f5a021c0fc822d04c6060c11487af049e2a74550864b0eaa2a746938d1084c71a6434e8b3e849f060c3d39337075a1e7c3bf422d8f4e07e499b82290f1208b46d68aec845b1e9c99b87ad010e08a43cf8789049e))) (q (ReplayFast.packedGroup 6 0x15a4022802b006e1e643de87970a1600a4283807b05b61b445b28b53031e2d349de81a116962d3c08d8215014a167c084827929a212cca7340a5809e1e643ce866b1e2e124c007801d01862d541a08b4880e701140398b5c80f71e643c187810f2e00a416d86f280e700ac1228c0b05b6063c5cc803717ca2f3407c88bb17f501160228b5917e201945fc94d317e601a627f802a80a31e04877404596b22fe4285802a806f1eec3cc879d00e601ec07d8f17006e29c402282f3068a003a022c045006e00ac05280fb00e615dc8c38b5d0a0e2d943dd81d70eda29c408a807b16a63c5c24992cb0da20b940cd8429031e2d445a58c9d169a014419e811b003a2d5201bc07301f63c5c2498025006e15dc8c392cb0da240ac03d87bb0f021e1c3de879b0f3a0b9c17580ed00d231dc75e8a7102d60cf46748055205a2fc40008bd9177a2e840b2805124bd03b61758bf500e603ec1758577230e0294076802a81f701ec0528073008a1e643c187810f2e1bdc014876d01f62d7c60a82e702ee060a07dc0730f321e5c05280290eda011401584f703862d8a03dc04500f5029602281ba80e70114039807b85c20b7c5ac407380f61e643cb807305d60294689802917f1029603d879703f20614039c07b008a1eec3cb80871cc601ca03dc7830f021bcc4c6878320561c7c02287bb05c20b645b58b6916a229c4022902b16c21e643cb8cb926ca2d745aa86bf0e162cfa022c7bb0f061e040528e63008a254402280a50f7629c465c902b025e3af43ce81290a8a15a41cb82b9006e1e6c012816b0732341c03d878104aa05ec0d781e70f89011601580fb0a16029481587bb14e232e42a282b9006e1e140978ebd0f0e0cf467488b3068a01143cd80250f3a05ac2498e630da21ef43768bd309062e9c92f8be081f7029481587bb14e232e42a282b9006e1e140978ebd0f0e0cf467488b3068a01143cd80250f3a05ac2498e630da203ec5ed8b8d17461bb408e801d179904be052902b0f7629c465c8545057202743cc879d001e086207dc0a50f7629c465c902b180e151404e87990f061e5c38f8c1101f60b649b28c0f04322f6c1cc8b0c81f702943dd8e630f061e0437940cb97e214fc5ba40a580f6029401580cb01f6394429f83dd170103ee052802b0a2213fc60a853f07ba2de2065c07b042603ea052c02b0f321e0c3c0879b0f3a0c9c052800f05ce362c16c8f1909ce0412052c327019604bc0c48229232a377410c8b5d00561e5c3cd8b690a0e2d943078597014a10a45ac421984520ae40128ddd232a045401587970f36011412282330c1e1a0c34582470a162e046158219176d091e3cd879700560914119860f0d161a0c08a8b77175a303410cc0b70b2e08640ed947f014909162898b9a8467302c116c50b185101160228043177d08a60c4802b041a14fc082c1050427084c2408b5e842713c427f8b5c841b2e045bc84ff1691062617082eb00d21e043c186f70f321e5c5fc8189005107e65e7808680d30bac17081290f061e043de8ddd0de64904034412f83f204bc0e1c2eb17e904be0fc80cb025e00ac0e18b630413305427f8c2283f3032c097802b02ee070c65b41e78d0a328a0e1c7bb038505de3dd8177038740ac65c854482ef0bac5f982eb005613dc5fc412f80561eec3cc879b16fa04bc5bb8a710a962de424f84f9099601645a4412f8056140c5c040cb825e027419387bb02ee070c0658a710305075e285850316c5060e01587bb0f321e6c60a85030a2230140c18b5e819700ac3cc87830f021e5c3cd81cf01963014285850716be305c170860f0dee3fb401441cf8f7629c20e1c177013a1eec5388c1a82ef00ac266817700f613fc2798e510196303a0bbc17703772da40c2c2eb17f105de04e802b0f761e643cd84f109ee05dc6048b630307107c455805919c505de01584fb09e2133404e87bb0f321e0c3c087bd0f2e1e6c3ce80cb16ba2efc60582e10c1e066434586f7179a2e341078bad0dae078c3f040cb86d604a43c187810f0e1ef43cd88ab0a623b7c18f871f019652b43e4412f813a00ac3dd87990f061e043cb879b025e107c5388177030613fc455818505c2016437b8fc30052152c0c4c0870eda2f3a0c2cb55065a2d42097c09d00561eec0978a7102ee13c40c1cbc7065a2f820bbcbc1065a2f72097cbbf065a2f6a094c79b0f321eec08b410b8f321e5c565846115bd03b62818bf0814b209c92887830f0204540659335075102266118b69005639448bb8505181d01ce5a98b5f0dba2daa016c12f25e500ae9cc80a502522c140448a1100e62b544bf80ed157200b48f58a3b021626c411a802b026e4c3c1e98a95051e34ea015c4510c8e083c10493ad013a070c389833705f20a3c0158af281db00b476b808702ee2c0c872828f01d905de0448a11005a47ac51d812911e62c12076d235005902260bb8b03005a02240764177805a03b41d781db0e122b1c57683cf026e0932076c129160a2ae40bb8a95030628ec2278a65253e2c0c17c80ed1ef2021a076c129160a076c55c802d02ee2a540c18a3b270e1ebc227929f14ca2c0c076830f05f20efc4bf8fbf09922bb40a08cc481db1e64394872b0f9a021c35180ec830701cc56a8129160a00b47738afb02ee2a540c180552672220c57b86490e86169c30c81b1246a) (q (ReplayFast.packedGroup 6 0x1e5c5fc802900022fc4065805929a62fcc37b84fb06ea2fdc075819901e608440b280c3175500063cb80450f322fe401486d1001200ac01b87bb0f7a1e74278850717e62fdc376819900020bbc0b2818d009e0ae45388b970926003c1a0811b003a2f62022c59700d1010e01b8770801301ec00480430f2e1e6c2cb8cfa801300240858b6480130114004806b02164664605406b805601ec0218597186608b2004c02b008a1e5c3cd80091a1a01ac28284f300e23052035c02b1a1a1e6c022879700e20222004c0370f321e6c3ce8009182e2f9c035853f16f20f74193832f19162f02035c79b0f2e183c3cd8799005601143428baf00d6304c24f853915d6362c5bc8b8f022a078c076406b808a1a145d7866b182a010c01b8be701f201ac3ad85532036221c0ef8bfc801300ac022804309f213fc61481290b2e1a140968c1f0ab62ecc01b8be900d6010c3ad800917fd04b65d9803717d21e643cd849f0a722bac6c58b7d17222f0c0f18f9b17fd04a63cd802b09fe2574614404580861e5c3cd807b008a00ac08581290b2e33ec60b84ff0d5904a6085802b008a04a412282328253465403d411da9ae2f12082c5fd0e8d01163dd87970f362d9c0828b4d02162d942f48747169633ec022868e821701ec3cd80430f2e3e5a082cb590f761e5c3cd818f030e2d943478cfa8113301460484f916b901ee0218069806e1dda032ce47162901160c98b58808700ac021803705e21e643cd806500d22d740228b631b1612745af84f716d101a6022806516c6140c5b44065808a01940348c0903ae308a034c04500ca08243cc879b008600dc7c7916280cb25c4021807a80931eec02440518f321e5c3cd94e71629012665c8a708087012402280370f321e5c3ce804317d2308c687805100ca01a414a832916822f7c1c08fe708262b7a034c037008a01240218c2300a20b6c3de810b00d20d2a028c04517ea010e0248051020a010c03480890f2e1e640144089806e2fb45e3832917c1010e0828049008601a620c8fe68087014401b804500d22ec402487bd0696042c5f68bc717c2010c7288089217630b495d8c20808700dc02487bd00a20d2c0858069178e01145d891f10fc64384021410b8f321e5c7964043806e1e045f68bc717c20c1c0218709185a0dd445b410580a200dc17b407d8f321e5c3ce807315bd01460348049008a00dc16d805117c60b6c5fc897104f61d8c082832700fa0d045f78b7506b6133a082c7990f761e74a328c470a9d01f616d8bf90ec61e5c3ce87991a1e0a3c3cb87bd253e4394568405184f60124028406980d20b6c5ac406980922da43cb8799006e2d5c0228b630ec62d044ee879d1a1e04043de82f716a204148e9829506a60d2c29c8fe716c20fe42a98b5b169a0d6c11081cc809301a40248045021601f43768c23185a04745e382db17f104763b0835d008614146078cb91b022e02021c0430f2e1e743b08a8b06ba1e647768295168101f6022804900f904568a48bc2821701245b4407d9ca200aa034c049006e2fb2024c03700922d5c0228be90a2200aa024c04500fa01243af8763184a1bb402280691829012603e8045009101965e182db17e901263cc879b0056075c27f8511182a30248b186ed197201946128b7d00922f0a03ec0450f321e6c5b187630056075c27b8b5d16be32e48b186ed169201945b58b5100930d746c040458216012402280370f321e0c3cb802b00520bc4094811d0a6214fc03e871f0dda083408a8cac8253141c2858b64823b2d742898c0a80fb00dc3de83530f321e5c269807c82170124022803700560bc4085811d042501f603e846c823b1e643cb80290dda15a43c081cf0212167c34187c4822b00dc27f83dd17ce0cbc5e0410b8f321e6c29f804901e6011401b879705ee0bc401482d10056009c0cd9195041a183c3358f510422042c0618b4f09fe2eba085cb8f09fe2d2a082cb510d7e2d7207dc7a5148101f601b817f16e62dbc1948b7080e31a0c307404996d201c40248045006e0bdc0d0803717da300c02187bb0f7a1e5c3cd879d091a2edc10b8477033601f424181db19cd03ce3cb879b0d16183a076c03717ce2ff45d790b716f101c60228bc6809303b4022802b01f630a40158037020a2d5c5ad8b5f06b601c42778b5d0a6214fc5b08b490ab60124079832f13ce085c1128b4f20262d9a082c02b006e142427e8c0517ce14fc0968b7881f72d445e084fd178903b65b48c290ad200ac8c3824480f700dc1784073852a2972022c0370f321e0c3c087970f3a0114039806529a614c416d86f7010e029403d8917130a1c94193830d01da306c6108b6917da2f4c038855b01f20d643e48c0314c22edc10b8477039103b61a0856d0962533c3ce87990f2e343c3dd87bd1c0e296c37d814680f701cc03294d3008a0b6c3cb87810f061bdc04380a50ada1e1c3de87591e7e03b407d86d700f62ff207dc073008a0b6c3c0878300ca534c37b879701da021c05287870f7a15b43ac8f3f179601ee214841900f503b6022807305b61e043c1806529a61bdc3cb8087014a15b43ac87bd06e612c401b879917da2f8429f8b81069e0cac84240a5979e335203dc7990f2e41e437e810b155501ce0158105008a00ac0398b69048a08cc16d818f173e00dc5f68bd301f222ec601407380e6) (ReplayFast.packedGroup 6 0x89a096c00120c504a6000817c823b0004714411b8002385a08bc00121bd0456000939a8223000496d410f8002430a085c001206d04160008c3e820700047f9410180021b9207dc0010e9d03e60008ffc81e7000491740ed80024dc206dc0012691035e0008284819f00043e040cb80021e52061c93f0de2030c07d809e818724fc378809f14960eb478e40a5967e2a145108acb12ca291a046c0f713f22954a118a7481172d048e993068113008c01286b480fb29c42b48f4880f718e400c407180021884140403781d20ef200cd39900310086380802a803300dc00c807116650066000801114f62b0c0d480190c8e0084596870300f6290c81b8adb06a22a84029828f18b64c1c0d3405380a640fa03dc1a900422cb43818011225229ea010c07b165600840d4801923d6054c69f8a431e9e2b6a03dc02108160062010c02100f5001e1c085830cea1dac32490b3000d01ee0d48b2b00e22ccc2c181f3002e2c2c00c80db165a47ac69f8a4315b6295c77240718002004453d80190c8e4dc43e090a71586115c52183af15b601c406e8e35165901c60088a7b15860ebc52181a9154211849728b31050e07940438aff1659008600b8019136a09740108b3300d3336c73a81450e820b52010c001006e2b0c00c8ffd1486004453d806915424c2c596802116623454035c8f3010d01a60008037158600647fe8a43208e415c56d403780024dc400cc01900e206a200cc06b006e00644da8008803301a4035807b15420eb450b803716622b1c5858019165a2c743d2930f196a3d9a00cc03700d6285c034807b15420eb45638b0b0c12006203dc06b136a00dc0d4806d00e301ac58e8a1700d22c2c99b85fd19d901b620c87af227618240b090810f920f04330840101d501ae8d0803680d3004401b91a114f5013e2e0802a809312cc015400f800248bc7f983fb15fa0f540074037a73200dc56d8b2b009e012450b801114f600dc72d8a43036e04440a08127161501260088a7b142e00dc027875b036e419c1ad8049161605040454049802201ac5968069158629ec6bd8a43052a07b420c87af009101ae59680691586013c035894f148501ae027801114f60a5444b81ec80d3004453d94cb21ca013c50b8069165a0a545218399047e06a458e85ff24921dda034c4310022013c9f4808703ca2cc434e812701ad01662c185ff0cf9013e9cc804e80a3113c6748445075606c405c83cc809f00dc0278adb16562ccc0d489ed0bfe2c72027d399142d01261df8d348087000420740378086105c01b404380862ccc4da8919006d010e4da803703522aec01b88830e52001c02189071655010e4da89ce806f4e640218b2d1542004453d8eb510324e64008803714f5010e21493990086290c0088a7b1542285c0938b0b0282011400b83ad07a20a3c9f49235010e07c45984045802e01d2021d399142e004453d8043026e05040678b0a80874e645508011261e29ea01bca17154233fc585401d8f5e225c99c88c9084a220c3a4804b011a19a2007c6b3006a008c802815708bd002630490810d6600d4011863f12f6058445082a9044603aa003c701010d000600080090f321e5c3cd8043003a001c02c9163131a0b8c0528086800f010c00080090f321e0c3c08797000e0114014400780860024003802b001e00043c18781181e13bc60d80451bb9001e021800100121e0c3c08037000e011617186f2806f000401b87730056003c3cc8797131a00a460d84f51845010e015800f00862fcc27d8bf8808700ac007804917e2141c5fc400f800200dc3b8800f0012063400080090f321e0c3c087970085003e00080090f321e0c3c08797001e0074021cc2900521bcc1718bf6803b0004021400f995200040048037001e1dc400e8001131a00dc3b880090f321e5c3cd8029185a2e7c5f68c2306ba156403687610202067c5db8215183a074200ec10f0d064042007cca91866466481586830f761512003c0490f7642ec2a24001800200243dd87bd0056068c0cb80071726120c27d8507171e01245c640078002002400780370f7a001c1a9834b0206068c00e87bb008a013ca6b868f12f62e92027c79b0f2e1e6458a8037178a30a4a6886bf0eee14fc6054045800200240078037000e0b8c193818b034600740158105176a2fac5ce8bd107da3002007c2e90011001e0048001032e068c00e802b006e1e643cb879b000e003c5238a3f096601140828c29181611b429f8776808b1eec5c28b93171a0b24529400f803a00240008197085200dc0078b85170e2e0c03e84771715003e00e8009000210a40d1802b0e521e5c3cd804500fa003c529810515fa53440b68b1a808b00ac5e2811d178e1d1c57e85fd29a1001e0048001032e068c00e802b0f761ef43cb879b041e0114003804f17522dbc5e281e30ffe1d1a027c7bd001200040cb801d0f76083c02881a3008a00ac3cb879b0f3a0a542148a6d14ba04140074007806e2e145c3832f000d011601587970f361e7451f8c69172617f4520401d80020674004400f806e30045f58477176900065fc80010f2e00ac3cd801d17e613ec007401d80021e5c015879b00922fc4283800f8c1e2fda000c0090f321e6c0008bf500562fe428184f717e253545f940018f361e643dd8009021e15b40228117005619ac3c187810f7a)))) (q (q (ReplayFast.packedGroup 6 0x2c9c8a98b19190a49ea05ec01122da001c0608295017a292a060c00700fe2b8c4ed80c102522c9c5a3802b18b6352c0438b19023f07fc2f840c1800e01fc571808f13b6047c05e80c1159e10a409281fc825335cc04390a50055046e37f802a81830044872916c817b01fc68c8ae280ff030405e83bf1c7201fc05e811b01820efc8208ce880ff046c5a3808f144a01fc59c8ee71495046e060801d017904063d7933911920a1c1df844f270a396c0798c4f0302046c0e9407f80c2015400c80bd002245b40608b270b4e023c5128883267219241df8b4700fe292c1c080ef0c32001c0d8844912920be4729407f910644ec02a83bf0f5e4e140a9807f1fde040445b40bd802245b40478a25155e02f467f8b1881ab090c58c40bd955e030406a8b391af602f202cc059005502f6008916d1496048c05e8a4a82470eb471a800681ab2abc06a8007164e1e9402a80190b4e023c31e801122da0eb406089db079e4a5c09b80871c5a24143d68a4b0c12500c0a9812312f64d8c0b185ae81ab023c008916d1332093205ec08f144a08fc008916d017a049c64240c181822ce402a8019164e169c0478a2500aa006456781b5269a19247189339155d0306060808f144a08fc56792f3155d03060478a25047e2c9c99c86490cee02b62ff802a811f00448b680ed159e0ebc0968ae301aa023c09480071c6a429c525408f81aa023c09680ed018202b472d8127050e05a400f40ad825a2b8c008916d01da2b3c1d780071c6a02b206ac149149604b4571801122da03b456783af01aa0f3406082950252001a0a4c01122da03b40098ace825b03b4567801122da34fc07c812c811f05240478d3f15c5023e0a48061168e023c52580ed159e0e0409493eb155d05260768acf002245b4047812d94964c2c003408f80aa0064320801122da03b456783af13b6242c22e808f24de2b8c003832101821c8c59383fd010d04a60a48019025a04a20a4c01122da1ebc62b8acf075e47ac52580dd079a0a3c3e48665110610645a387af0e5234f47ee8fff1b1d04a630891eb159e1ebc09480dd08321ebc44187c9040634f48a68668825300448b6805524de018400c8a4b168e0e04960903f026e26c40948235036210cc7888204825b315c00c84511fb206c43d781298f92273459340d5959e2d1c96080ad87ea292a02fc4bf00bd02962d88018814703f4051409198ba0062047c0d301a901b6315801880d30df4a16400f920a505489d80550c821c8c1288f51015a185410540079392001c02a80191646169c007825d01f242bc0158b15002e17f40348017011e2b7c48d817e801f001c02a80191646169c0088a851442003c58a8ced00d717f401540658bf24bba007c00700aa006459185a7001e2b2c5108055003206d40478adf1c62374c555400f800e015431f860912f637244e4908114420044542808f15be010c1e2800f148e2d041c0806d15561124987847f05f2078c1994007811e2cd4003806b02ce00ac03285ff164501960158065117a2d02032c08f15be012c56592f30cee3f345554007800e03b400c8b23005628840478b351e422b7a003c019166a2b2c0c38acb00222a140098065166a023c56f8a4701222d04591802b0bfe001a048c019166a2c8c143802b0bc2021a032cacb166a00445428b3f0122005c0098a4700ca0a9c1438263010d024632381db00322cd40ad8b23005617fc048836705f5024600c8b351646192c0a480870056023c523817d12461d142c18b40811f023c1a48a20811f02445658185025a023c00c8091166a076c094801113920024052412d81222b2c0088a850252291c0c18b4100ca00ac2c18b23284617fc00c86750b62192492d812c825304a44e4845500222a147a28b151a9e03b468141298252324459a412982522b2c00c80f9030f2884a118b22830b00445428dbd1629060e85f8d73074606140488e8b1596291c0088a851392021c8558aab16461e8459f869d03f649548ae93250e2a2c5400c85a10362145c0c18630830b042c1ce818500864e7431c8e9d002e355a0c2c39d286a00445428acb02162cfc5918287010e1a740c181fb1629060e59186370c7a006459a864b02932c8c2d38b35164635c4015412d967e3f042fa406b80d603b4565818315be06142309339155501ae03580ed159600440098a8480d70524035812c8293023c4e48d2b038a0192035c08f01da2b2c523818315be272459f8e8b02922d0403285b113be37cc7f484bd155601ac0b6ceeb1c7105260c18adf01da2b2c745808f0cca19245918287010e13a401584d50bfe41c42d18b15029211845558883100210647994149811e2c8c01585ff01da2b2c0088a85207e3e847b58137034205b40a4418580222a140768acb03062b7c31d83af08f2439423d8235086a230c194845d148d060e31d8457019d05fe5238b1516823b948978fdc82fb2b7c5558011150a05ee4be90e480cb291c00b8b4113920194510817b08ae4892032cb1500222a140a080648123004454289c901222aac22580ed14423d1467f8b14824b0494100417b95be4b0424481778b0600aa0b6c45b150a11740e38acb036201540b6873f109a12a4722416d948e2b2c9b48b3e829318ec0a4820482d7173c57541658cc6097a0a9c44f1f3d051e9cc8ad8825f015400c40018002) (q (ReplayFast.packedGroup 6 0x310c0f58777003e20ec17582e720da1b2c063803125e1007e030800124861af40f58777003e012c1d28003078e0a1c01c8095040e02dc6b380250435012e4278ef4807300043bb83a5050e00740018793015e0f1c1e2806124861af4008803920da0bcc02581a5242a051406080c6809700442908127117d00e6000924300221ddc1d281eb0ede000c1e28c430f22007447a9399018e26bc018c7c90226199c30a401f80021ddc880924312ee1f241d387d303ed000e00092430006310c0f58777003e025404d8f9d0f7e152a00fce3f019a1f22001c0010eee0e943e4802300c2000492186bd016e012c3b781eb0c2a00e4011844101f6365a000c28700c200440018001003e1ebc8c080dd084a0efc44b933920961af446480bd0c4a07dc06b80cb01120aec20c8d04803f000c1438129003e440487783c50062408c8254031850e43bc0189142803f000c09487a7003600441438fe70f1a000403080a7024e1af491682d7004600d401c81330176007c3df802b226e045200fc113088e529c0e9400180060a1c22780010f1a1ebc6464001800206b42278003050e1d043e381010eda3f9c1f5834a800303cc001828700c218ec7ea801702b20002001c003089e3d1403080cf0006253c079853301ce113c06c8287002e1f1c3e4876d295a0f142a0853d18e213a41558fd080074e6406780e90ee20184a1a86bd0372000c06980e501b2004409087bf01aa08ac04987c3046225240928127003e016c87d4125850e033c0748771000604843df943513fa03543e188c9051a034c06c80e50126021c00d869d05e248ec2248793075601c499b877e81ab0a1c043943500361a7403087c9014e049c003942705ea449406a4121a86a0394377811281d3018406780d90eda1f1c3e5878d295a1efc00180d301ca024c22480e924760bcc71080d50962006c0538127022a00aa06ac0a70f1617740cd80d481d3033c3b687cb01b21f1c3c694ad0f7e034c07280930892018405381270f16000c0089117063614c425685dd01aa066c1794003819e034c07280d9050e0184074876d1c421f1c3e5878b0f1a029c0498449295a1efc1758003222e14c42ee819901a9000e043898f0072400400140e992e60184a1a86bd019e06e40088287010e006c025802b003203a400386ff023a287c5228a3313d63c84520411d81ee29d44fc8f2114b9045614380871f6a001a089c0e51c2208bc4dc40e981ca036465d8d67063e479a06ac78b0bae029a067c061019e03a43a587cb009619a2067c0cf228502f60e98fef026202f2067c0cf0022396c227839e819f10946ed806100221af40609399018f001c48189271c5a250a060c0112732049c4938943132e33fc475401f850e4e6400f40bda0b6032a057c0d721dd00fe9cc803f003634ac01f801b0e7e018405783a30ede06fc2ca867f029902be01f801b248602f401f801b02ba0044298811d08be02f401f801b1162277c05740bd807e43f400d403f818202f421c803e817b03040678115000e031c1d780bd1c6a28ba05ec0cf018e004408a800701820a1c043869d00c21d6c0918113146629143d183af01aa02f409f90e527d64bcc1608297048208ec1f98fe9070e048442a40c7802203040634115819e030414380870d3a1c240088127002e045454482a4822b049c14380870d3a00441d781250f46058c08a801e82c70a1c043801702e9049600b82a7145d045651f80bd0b7e1dfa067c0c100220a1c0438a55151e28c41d68125000e049c00f8e33157d030601580c1050e0a3472d8007010e033c0a981630766045494b41638dfe4d043218abe822b0a1c0438007019e054c6858011022a29d41918146822b001c14380870dfe01849a085a700320454a5380ab08c201fa0a9c6ff2682190c54e40c1850e0a3472d8007010e1bfc0088d0b0d3a030403087bf06ce04b40a9816314a22a9449e8a9103820ebc6338a790efe4cc436185850afa19442d485ab096a0a4c18081d882c711743df8007050e021c37f8011073201841d98d4b02ce03dc53685e12662366400c84b10b4237b40b14167850e021c34e8a7f000e0a1c04383670732342c030816682c74fbc0b1829d084d059e2d086ff0d3a352c3df9307051e059c0058e010962058a0b3c7bf0dfe1a7470f80ab2436058e2eb85dd0332066c17641538dfe1a7452a8a8f26824cc409f8ab3157d05261d783ad151d04b60a38a9f1642387c5604129850e3f9ca1987890d6643ba092ce2d151d035651883af145e044c1f840c794a2295451488c114b90306143922d05ae00c400880c71e8a03543c580c1024a04a422f83a3039503060608007050e021c01586ff13be12c4998412981aa1e2c0638f450022049422f83a30cfd04961438643245a0b5c01c803500620fac7f38399069a1ddc29f8f7b185e24cc07140d58182001c143808700561bfc14682bd0f8e1ca437040c7a45a0a1c16b80c107d6005c06b81eb006200e401a922d050e13ac45580d5018e1dda06ac0170f92450c33385ba81830a1c65d8d2c817b28a49878a2e811f350c043407f801602ac8338a1280ab11ec52e401b80aa00448b6808f0036035459c4055824e02f200dc0bd00aa01fc571808f002245b44ed89cf155e0eb400d80c1002245b40478a2510862c62060c08f017a00448b6828f0056) (ReplayFast.packedGroup 6 0x41e483340418d6e28a42188927005e010405e805b14b902f608f800c80b710c40208065003628a4017812f14ea169c54588f300b61eb40434065945200bc4938008808329b435b8a290862249c0178017025e2a9c02d8a5d010600340ff804100ca2b9a02dca29086200bc097805b0c92185c28b80bd0e5203049a6932b13f10306331892702ca220c52888c1055e006a05eca8b08223f7400d8e691519016e545898b08223f7400d90b31519003e007864902660152007c0c1010e3c3c5148431005e030404387ad23be04bc4938aa7027e145c734801b1512414c02d8a5d08be003c4608a5080b71a8c3d6812f086234fc0898e7513f2016c05e81b51b9d03065148431005e2a2c09980c100362a247bc40c1825e2a9c00b84311bea1a9409f85171a8a041401a80c0827f185c0974133945210c4431802e8253280c0a08abe824b2a9c88340b18162051a057c01114b9025e04b80af0175048659d8a451e3e03da058c0b114e9047656e8fe5028d046e00387352251041e3258aa4817f39b4074400d810e001c34c80110052003449389cf14ea0a3406686c10dbe012405f800914d900360038087192200a408d8c5b052a00448d5869908ea273c520828d019a1b0436f8049020e0024006411b9922004410f41159582043603590728203020c81f408da61e2ac2041c269126e0d240868083028223ac046811502020152041c011124e020c04681158cc22702089c3490202004449389cf00c604bc4fc81b519224c94634410d98e604044cb808d21b2198402a408d8cc60232080c001134219843318429026e040431e86091a8e4ca2080c429026e220c3758d3d255a500a07dc69b0d8a4cfc06191d281eb373455840e996763f94594406d811201b2073c0a501121762072c0870236001a06ec56b23dd036605b807b1a8a02ec036803528ed02361348082807300e4046823501071f240418016811b00045458047803226c45144039803228a44fc80f7047e00044d88a8a803300e452a89f9003211540858f4500f629b400b81b52269006606c89f901ee297453a80190c9202b453c4019808e03640008a8b14ba27e407b823f011a01ec00c80a51f4a05dc33e408d8072023206cc03914aa27e40978c91036a297453a85a7269a1924718933914a1011e01c8a550362036452e804701ee04bc05e8e312276294206cc45502163d146478055802e1f22023c03914aa000454589f903620c9c4908a5d0c5208fc0f4804700aa3a1c03484650706279c2c086790c9e29d2015c4ed0055035e2bf802a81ab161c01540d38a0600aa067c5070055033626a802a818f180401540c38e0600aa060c6110b7502f630881d4803318b400c40bb8c62006205bc52b003102be2968018814f199c00c409b8cca006204bc5b70031024e2dc8018811318dc00c40618d6212ba02ec001116d015e250816a80a300048cd404b922e055a01cc0390c7203ca01cc019089e040c07b800100a22a2a017c05700722a2c07b805d0032012c53a8fa514da4134258802f20a23d1c687857b0f1e3b643b2405d951603dc028c0510055015e01c8327189101462c1892314e9012e1af80f5010e12c42618d85000d00e6545801b007200fe394872b1326021a01cc3271512006c54580f70072460c04388730c9200ac7d2907e8073442c003802b0b061d947878f748063442c1989183000e0a3c012d3e9010d007e1e58ce7047e11fc1bc805105f20c4c00d8f79010e5044003910b002e29da00ec2910c51005600889f8801b28fc64880aa800727ac11f8a328003000401f93bf00020a1c043801d000e003400a80031462046c3d4400380c2000401f801d000e003400a801f000600641f3930b148a1ddc015857b124628aa00ac011001a00040128a89007e006c14380870d3a35a2006c001007e005499c8649003e1ddc2bd87710e520034012801b003a001c1438087000600643d78061214e40b462a802b0dfe00c40628923158100c60188433230500c674290691cc211dc0a34015803a001c143808700060064000803f267200c411790a70056469437f8fa31d2a135400a81b5158100c6000803f0f5e07ac00180610cd10076000801d007d007e000803f003a0e6400f40258002225c01f401f800200fc3d7801f03de009200fc0012732007c1438087021a0b841758001007e1ebc143914d1c3226bc02b4025800200fc3d782870056386420c8490803f0044003890312ae4c2c4934003800200fc001801d9cb60372001c01d00060e64000803f001a0184008839f08ba213c01380950132025c20c805c803b000401f87af0e820a1c00193bf010e255c00d8263054e240a001c003000200fc8c093390cce450a001c001007e1ebc6a68777000600743338e3e803b000499c803e8007025404d86f88003000c0008cc680070004921828700c20074001878b014e1e9c09380870036001c00f8025006200ac37f81a3031a06642ee81530eee0b8471e402580c2000c053812700020a1c01284e906da00c600187a700c212c41438087014e049c00393330055009600087490edd007e030800124861af400187a7014e049c0088007050e021c3c5801d0ede1f0c79e8019003e1efc22585d9026e00ac08e86ff0185007e00180611e8a029a001c01d00c2000492186bd002244040018791078a))) (q (ReplayFast.packedGroup 6 0x7600e800715a2004400fca8b23a6439200ecd3f00150056008800b002a3544568401582022a2a005c0010016052c00a8327004a00040058a2715ca32fc81f8ad1204e040c59d862903624e1c046401580020094005814b002a32fc81f930f15a200fc5584015802a001c000800b004a29345138e4f16350056012800b0002289c58d8abd004a002c0008cbf01022c6a005c00b003e28cc00a8025140e02ac00e8e071c9e2af42588db1000d007e00a83cb004a002c673801d207e2ad4532814c8017009400f8015003a002c01089eb07024b044d88033051e00b2019d0e521920142010c01f004a0d9c0818a1b003a005c00580c702ee19d46a98649004242cc043401f803a005400581411c0e12c41e9828f09be0124003400b802a0074005801f051e20fc51f802d852a48d4003401f803e002c00a8025142600748648a9d14ca3a5c51f401f801600741bc8381147e0f648688033051e021c62d8006801700541e5802514262afc81f800b00c61184016400b804a00545098abf003e0e0451f801d14b20f9c00b903f027a04e487283af132e264400094b31612021c3d08039154e16a4097803b0016001ca66807f08ee01bc53b86e080731dfc94b8084803f4fac7438a9d00164ce4092812e802b04d40128015015e004401280390c9200f453a85a3003e0094023403d821a29d200ec011003a29b453a810d007a0094008801d13f229b400c8a750b4628a401c86490085007e008823f003d010e0088ee71362007e07b81dd0c3204ba00ec01b003a1a6c003869d010e1dec4cf401d804a006c01e8017003a284c021804f001601fc11f8ee708fe28fc1bc8a77003e1c4455f816705f210cc05c404f804a0074509812f154e2c2489f8a9d007e374c55f4043828a40fc01f8abe803b00743be85a3079e00940a08a14803b009400e8141142a44fc688803f02ce280c14781fb010e3b0c03580070092171201fc41900b90076012801d021a285200ec011003600f42e485c7261e04341f18a9f007e2c84773801d25c100fe021803f1482033c7ee403d8022009467380ab021a051a012c0ed007a00941f381db0022005c0278a55156a014c02f8e390f260eac1e694b3051e043a02fd1eb000e021c39a8c5b051e01da029c011157e28c41c0895314aa4b044d8821700a20a3c10e93e9010e00846ac8feb01fe05dc06b81e080a3085c1e98331066e050c1b080f1014211cc42d87ee809f0044000805114ba010422e811101ee29b4027828f046e04dc94c8a74809f47ac0038a6d1f4a013a020c011001f0104007800680a3439401e8025051e01440298a3f052a10640038d15010e33948fd80211f010146000801100260a3c01e805114660a5400393e9010e23cc00d84df096201a4953904d01610146147803d004a017c14a800711061ca47ee8d8f246a4fa40bc83c300a1017e01e8025207e04ec0a1801300be001c061804926620654842405f91fa0a3c35b93e9010e02140fd8a40807b00040088a8b01da2b44009800100222a2c872800100222c6c012828f23a6001c02f93e9007a402c36784b1082900f6043841913c644ec5948ce500d603347be80b316fe38bc77586610802413483d80ea804b03b406a8129000200945728ab1007a001c1a88170807b2ac457291eb02f62932012c0d5025200940558a9d06a228fc7f48e2d06720dc4003402582520354012803d002628ca01ec129004a2a44091802501aa04a400b803d0036023c14784df096201a4953904d028d023e09490e501a901a609793a9279500f64b6801314664da447982ff0362021c01e800727d2359c1478335013a3cec0de8259035500f614a81550821009609480d5029200f42d28069011e00944608d99010e389c003869b227e2902012ca2f05fe00947ef408f88ba040c0494025851e0c9c4798025013d01a62d281290c8e006c026806905f248f40d8808f002628bc04f86a51fb5023e5b68fdf026e46fc5174069a1ca0a3c6bb9235013d013600d846121923fa498780692582013417c884b298a023a01ec12901aa04c401e8461230a43247f4930f08f211ec6cd8825060d04c606a81290262021c0a9800723d61a8c7138a2f05fe3f6a0a9c12901aa04bc34d8093163e4442049c12903b60d4455280931f52168c94c85c5026e3252098c8f30d3a07ec520845d23d61d9c00340d58252000455a8ad1151e04c41e581db183228c406a801b21920a3c10e93e9010e00847fa40d5989228c45478953010e008423c8fdd0ed6119c234872f02ee03540f0847e82630de41c08a311c262712094c12901da004452a4129802229745288461230a06c47f482f902522a4c99682351c0904a652e8a5100022a2c23092c1145102ee09492991581025e0a980c48127051c54f8351142900ee3528cdd00f602dc04b8725017600ec0498131002e032a0b3d0e502520f4a05dc4bf19c2017a04bc0970176024c01d41659b7a289a0b1c2351d11057645980ba82b303dc9858a4480830004008804082af12c413a405d8f5e0efc694840100b9054e11f8a02811b0004046414da61e2a420a2d30f153904fe03d810a80fb40ac03e8544826b00445364133949a05dc522411f8e9a021a017c001052a00ba07ac00723a603d454541138d321b146c291d2820b4c2c52640c18b4204d4052405b95ca) (q (ReplayFast.packedGroup 6 0x74003800b002200043218003010e00a434c8009000a033453a8b2900261b0436d802b0ec9001600780030002002c01480050c86398c7c0800d016a11744bc815b1ed9003600380030002002c01480050012190c7318f81010e004400c800d1652004c20c828c801b00240038011000a006400780030002002c01486431cc63e0404386990f42004c000800b001a40fc360813702ad0036513800d1676106402d4013875e3262004c0010016000c0148643000a398c043800f158203343d080070d323e0436f895700022b4400587290e56006c802800900162b044ab800d156a00844bc812a800b001c00180010052003c00b8005225228c2002c007002200040058643001e000c0438017002a1e841d786990016044c559877e8007003c0008011000e0034001814714ea2b0459480051892290458f801a800b002c0008b2901862b044d4800d002229d40028a15138640fc14781370faa007c033816d02590016008801314e9000e00180f90006003c00080071892005c00d80050046287c5228133015a196c00580a514d6277a011d0a901860412002c00b215e000e007800b0c86001c0028c49002e006c00181610046009c50f89028007003c0088007000605640624003801a003c00b8007015a00940618177143e000c33e4025800e0044006800101f6022c06980de800b001c00f832700020014006896915ca3f8456e80c302ee19d43b587650cfa194432780fd0059007e005864302c2007c00d8023004e29ac9f840238c1225ec6978992803f4c740044005802200640078001000a1c24734874d0a2e02dca2e85a70042185c05f804d020d0016000800b0c863e1400380110032003c00d80050d360a3c010903f003e04dc06186c10962019c2ee807d098a24543c7872919ed008656880c5012e016200fc00b0032003481f81370faa190c7c28b3b144e508c02d806701ce10641584017800200440208a54801f002c32180f3001a00440058001000e007c3c4879f0f5a021c00b8917001200842fc800f0162048406685f6801f1e2405b8119001d008600587ad010e1e2c00886430002175c2588112802f001c00f800100161e2c00886430036005c01b85d6803f001c005801f014a16cc01086090b9a00d40128007000200d400d800b01da00c40198023005d00ce3c98039243e3e2c0194039814a00047a680dd0f8900c6394910b05f200c490f83d7021239ca01ac00b0f1e03b432180010022003405880350072145c1eb871f0a8a02a43a8859e8073002c052800d00220004060811d01d203dc52280ef143500d600880ed0016000400680b10b6a1e3c02589fb0e9a145c04380c102410086005801f014a16d43c78001001a00d448b80092102008c18d804b298a1c9439480290a2e04740748fdd004100d600580010022001c00d80351bae00de25880fa806b002c00f80ed02be015c017403381a2110a018c793088100be2d980a513f60096064857303e9007e00080110016190c003801f0bb21d5c2eb8e57029e12c401280fb00350096005864300e20004006802501320254013925100f2240a012cdb7022d007e000801101da002c32180070c12005c7c2801f0faa038c38e8db70962032c3558113010d007e2e9814f02be045c4fd83c502dd005e006800b0c1217e4000801101da190c003801b01f612c42ee8137033601740b980f502ee19f406180031fd601cc983400d8016004400680010f5a190c085801700363c3c003801f01c21aec6a8897710e6080c11780fb189e47bc25885d70336024200fc0010016190c0858011000e009485480c3003d009600380110016190c0858001004a474c8d580bd005e1ce400586430216290452280ad000204cc47e8017003611d44f5867d00421dac11e82390e5a00b61ae81c8804b001c00b93070035005e589800c800b001487290a8801b00040068429002e002c56993f300ea190c079838f0f161e347a184d324760bcc0cf8191232500360058127002e002c321810b0022003400d8087000e039410f80250e560082012c011001a021c0178c5a804304cc3b2401d824e002a006c0010019005e000800b003a139c04380110852347c00380e5002e3e040668a7516523c7c6d28a40802f002c68f80e5000e10a4321808700220a3439c80db021601940a480370042029405b800f002e036405380351c061e241d090ef05dd00863d48d791481003e05b800e801b002c431800c803b018400540178112057200aca411e3e2ca2007c0a500d9002e0058017002a1d6c008800f003a2952005c0170016004408586470031005e00b801d801610a40224017802e00840628abf003a02ea010c00b0106005c6a88115157d005e1d78017079e0074005808329b9005e00e80550c92002c00b813f0cd62a9c9a6815102c619da00bc0150eb6005c03d866b1f0a015404d800b014e192421490d9091e08d4019401780aa19240058017003a0054335875b154e186430b934d0a2e23ac47289eb0852008421982030f8e2bbc39487bf004a001c016801b0a3200c4051803399f619da016c42904ca123c6f488d511cd0096394910b1e3e047c00d4021875e462c97282f9003646e48d1811a803b0d24005401580020074076801516762c6c0058b29253204dc43b81b2803b052c5688b1b02ca2b4400e80130295) (ReplayFast.packedGroup 0 0x3085e0002001c8cd0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42786 : (runProg 6 (evenMask 217) (s42786,get4 s42786 0) p42786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h60 h61 h64 h76 h84 h95 h100 h102 h107 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s42786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z693,Z4966,Z693,Z693⟩,⟨(R Z1389 u95 95),(R Z6586 u95 95),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2253,Z7148,Z2253,Z2253⟩⟩,⟨⟨(R Z164 u20 20),Z3666,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z847 65),(R Z5401 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,Z6758,Z1643,Z1643⟩,⟨Z2484,(R Z7344 u95 95),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z344 7),(R Z4247 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1038,(R (R Z5700 u60 60) u100 100),Z1038,Z1038⟩,⟨Z1829,(R (R Z6839 u28 28) u95 95),Z1829,Z1829⟩,⟨Z2672,(R Z7591 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u76 Z574 76),(R Z4554 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1197,(R Z6094 u116 116),Z1197,Z1197⟩,⟨Z2038,(R Z6936 u28 28),Z2038,Z2038⟩,⟨(R u121 Z2949 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z722 7),(R Z5045 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1433,(R Z6666 u116 116),Z1433,Z1433⟩,⟨Z2330,Z7181,Z2330,Z2330⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z894 84),(R Z5486 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1694 65),(R Z6783 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),(R Z7381 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4305 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1073,(R (R Z5800 u60 60) u107 107),Z1073,Z1073⟩,⟨(R u102 Z1898 102),Z6857,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7621 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4602 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 Z1225 84),(R Z6254 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,(R Z6980 u116 116),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7778 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z778,(R (R Z5283 u60 60) u107 107),Z778,Z778⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z6722 u95 95),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u126 Z2390 126),Z7265,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3963,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z932,(R (R Z5557 u60 60) u107 107),Z932,Z932⟩,⟨Z1746,Z6799,Z1746,Z1746⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7466 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z459,(R Z4363 u60 60),Z459,Z459⟩,⟨Z1108,(R Z5860 u60 60),Z1108,Z1108⟩,⟨(R u102 Z1965 102),(R Z6876 u116 116),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2854,Z7663,Z2854,Z2854⟩⟩,⟨⟨Z629,(R Z4668 u60 60),Z629,Z629⟩,⟨(R u121 Z1276 121),Z6374,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z7019,Z2145,Z2145⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7819,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3611,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z799,(R Z5355 u100 100),Z799,Z799⟩,⟨Z1554,Z6742,Z1554,Z1554⟩,⟨(R u127 Z2435 127),(R Z7305 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4103,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1002 84),(R Z5645 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1803,Z6818,Z1803,Z1803⟩,⟨(R Z2635 u179 179),(R (R Z7529 u28 28) u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u76 Z482 76),Z4450,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u7 Z1143 7),Z6006,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6894,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,Z7714,Z2888,Z2888⟩⟩,⟨⟨Z657,(R Z4723 u60 60),Z657,Z657⟩,⟨Z1338,(R Z6486 u116 116),Z1338,Z1338⟩,⟨Z2190,(R Z7080 u116 116),Z2190,Z2190⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z701,(R Z4992 u100 100),Z701,Z701⟩,⟨(R Z1393 u95 95),Z6610,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u76 Z2281 76),Z7154,(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3690,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u65 Z854 65),(R Z5413 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z6762 u116 116),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2491,(R Z7357 u28 28),Z2491,Z2491⟩⟩,⟨⟨(R u71 Z364 71),Z4263,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1049,(R (R Z5759 u60 60) u107 107),Z1049,Z1049⟩,⟨Z1833,(R Z6843 u28 28),Z1833,Z1833⟩,⟨Z2719,(R (R Z7595 u28 28) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u76 Z579 76),Z4567,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1207 u20 20),(R Z6130 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2051 u38 38),(R Z6944 u116 116),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u121 Z2955 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3449,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z736 71),(R Z5206 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6694 u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2339,Z7208,Z2339,Z2339⟩⟩,⟨⟨(R u102 Z286 102),Z3800,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z901 84),Z5495,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),Z6787,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R Z7413 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4318,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,(R (R Z5814 u60 60) u107 107),Z1077,Z1077⟩,⟨(R u102 Z1903 102),Z6862,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2825,(R Z7628 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4616 u60 60) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1232,Z6294,Z1232,Z1232⟩,⟨(R u57 Z2097 57),(R Z6996 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z7797,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z783 u12 12),(R Z5305 u60 60),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6726,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2401,Z7274,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z315 7),Z4062,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z943,(R Z5570 u60 60),Z943,Z943⟩,⟨Z1758,Z6806,Z1758,Z1758⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7472 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4386 u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1119,Z5954,Z1119,Z1119⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6881 u116 116),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u127 Z2859 127),Z7669,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z637,(R Z4688 u60 60),Z637,Z637⟩,⟨Z1282,(R Z6410 u28 28),Z1282,Z1282⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7034 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7827,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R u76 Z803 76),Z5377,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1559,(R Z6746 u116 116),Z1559,Z1559⟩,⟨(R Z2449 u107 107),Z7313,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4115 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1010 84),(R Z5666 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6823,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2656,(R Z7550 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z486,(R Z4461 u60 60),Z486,Z486⟩,⟨(R u7 Z1149 7),(R Z6022 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6898,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7728 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4933,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1352,Z6514,Z1352,Z1352⟩,⟨Z2196,(R Z7105 u116 116),Z2196,Z2196⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z705,(R (R Z5000 u60 60) u100 100),Z705,Z705⟩,⟨Z1424,Z6626,Z1424,Z1424⟩,⟨Z2295,Z7163,Z2295,Z2295⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z869,(R Z5441 u60 60),Z869,Z869⟩,⟨(R Z1658 u128 128),(R Z6769 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2504 u128 128),(R Z7364 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4283,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1056,Z5774,Z1056,Z1056⟩,⟨Z1837,(R Z6847 u28 28),Z1837,Z1837⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7610 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4581 u60 60),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 Z1215 84),Z6150,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2055,(R Z6961 u28 28),Z2055,Z2055⟩,⟨(R u121 Z2962 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z749 71),(R Z5233 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1447,Z6714,Z1447,Z1447⟩,⟨(R Z2346 u125 125),(R Z7239 u95 95),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z905 84),(R Z5506 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,(R Z6791 u116 116),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7427,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4336 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5833 u60 60),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z1951 102),Z6866,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2832,Z7642,Z2832,Z2832⟩⟩,⟨⟨Z599,(R Z4642 u60 60),Z599,Z599⟩,⟨(R u57 Z1244 57),Z6326,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),(R Z7002 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z7801 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z788,(R Z5325 u60 60),Z788,Z788⟩,⟨(R u126 Z1536 126),Z6730,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2408,(R Z7288 u116 116),Z2408,Z2408⟩⟩,⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z950 84),(R Z5584 u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1768,Z6810,Z1768,Z1768⟩,⟨Z2613,Z7494,Z2613,Z2613⟩⟩,⟨⟨Z472,Z4404,Z472,Z472⟩,⟨(R Z1127 u118 118),Z5974,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,Z6886,Z1977,Z1977⟩,⟨(R u127 Z2865 127),(R Z7683 u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z646,(R Z4701 u60 60),Z646,Z646⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6434,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2173,(R Z7058 u28 28),Z2173,Z2173⟩,⟨Z3318,(R Z7832 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z814 1),(R Z5385 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1578 u63 63),Z6750,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2463,(R Z7322 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z336 7),Z4203,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5676 u100 100) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1821,(R Z6829 u28 28),Z1821,Z1821⟩,⟨(R Z2660 u116 116),(R Z7568 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4478 u100 100) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u71 Z1167 71),Z6054,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z6915 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7741 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z680,(R Z4940 u100 100),Z680,Z680⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6538 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2206,Z7124,Z2206,Z2206⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z714 7),Z5038,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6642,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7170 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3732,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z885 u20 20),Z5467,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),Z6775,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z7377,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z387,Z4294,Z387,Z387⟩,⟨Z1064,(R Z5784 u60 60),Z1064,Z1064⟩,⟨Z1885,(R Z6851 u95 95),Z1885,Z1885⟩,⟨Z2758,Z7615,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z587 76),(R Z4590 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u84 Z1221 84),Z6202,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2071 102),(R Z6972 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7772 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z762,(R Z5253 u100 100),Z762,Z762⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6718,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7252 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3868,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z910,(R (R Z5530 u60 60) u100 100),Z910,Z910⟩,⟨(R Z1735 u38 38),Z6795,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2563,(R (R Z7451 u28 28) u116 116),Z2563,Z2563⟩⟩,⟨⟨Z446,Z4352,Z446,Z446⟩,⟨Z1103,(R Z5848 u60 60),Z1103,Z1103⟩,⟨(R u102 Z1957 102),Z6870,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2850 u63 63),(R Z7651 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z621,Z4654,Z621,Z621⟩,⟨(R u121 Z1268 121),Z6354,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),(R Z7014 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3121 u116 116),(R Z7810 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z795 76),Z5347,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u126 Z1544 126),Z6735,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2426 u63 63),(R Z7298 u95 95),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4094,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z997 84),(R (R Z5623 u60 60) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,Z6814,Z1788,Z1788⟩,⟨Z2629,(R Z7510 u116 116),Z2629,Z2629⟩⟩,⟨⟨(R u76 Z478 76),(R Z4423 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u7 Z1135 7),(R Z5990 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6890,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2874,(R Z7698 u95 95),Z2874,Z2874⟩⟩,⟨⟨Z651,(R Z4715 u60 60),Z651,Z651⟩,⟨Z1326,(R Z6454 u28 28),Z1326,Z1326⟩,⟨Z2185,(R Z7072 u28 28),Z2185,Z2185⟩,⟨Z3323,(R Z7846 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z827 1),Z5393,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6754 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7333 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z340 7),Z4234,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1023,(R Z5689 u100 100),Z1023,Z1023⟩,⟨Z1825,Z6833,Z1825,Z1825⟩,⟨(R Z2664 u116 116),(R Z7578 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4494 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1182,Z6074,Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z6923 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),(R Z7748 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z686,(R Z4950 u60 60),Z686,Z686⟩,⟨Z1375,(R (R Z6562 u28 28) u116 116),Z1375,Z1375⟩,⟨Z2242,(R Z7138 u95 95),Z2242,Z2242⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z695,(R Z4977 u60 60),Z695,Z695⟩,⟨(R Z1390 u95 95),(R (R Z6594 u95 95) u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2264 u12 12),(R Z7150 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3668,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1644,Z6759,Z1644,Z1644⟩,⟨Z2485,Z7347,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z361 71),(R Z4248 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1041,(R (R Z5703 u60 60) u100 100),Z1041,Z1041⟩,⟨Z1830,(R Z6840 u28 28),Z1830,Z1830⟩,⟨Z2678,(R Z7592 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z576 76),(R Z4555 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1202,Z6110,Z1202,Z1202⟩,⟨Z2047,(R Z6937 u95 95),Z2047,Z2047⟩,⟨(R u121 Z2951 121),(R Z7753 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z723 7),(R Z5049 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6682 u116 116),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2332,Z7185,Z2332,Z2332⟩⟩,⟨⟨(R Z270 u38 38),Z3757,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z895,Z5490,Z895,Z895⟩,⟨(R u65 Z1695 65),(R Z6784 u95 95),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z7382,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4306 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1074,(R (R Z5805 u60 60) u107 107),Z1074,Z1074⟩,⟨(R u102 Z1899 102),Z6858,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7622,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4613 u60 60) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u84 Z1226 84),Z6262,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2086 57),(R Z6983 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R (R Z7780 u95 95) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z779 u12 12),(R Z5290 u60 60),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6723,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7268,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3966 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z938 u20 20),(R Z5564 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1755 102),Z6801,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7469,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z460,(R Z4364 u60 60),Z460,Z460⟩,⟨Z1110,(R Z5864 u60 60),Z1110,Z1110⟩,⟨(R u102 Z1968 102),Z6878,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2855,(R Z7665 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z631,Z4676,Z631,Z631⟩,⟨(R u121 Z1277 121),Z6382,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R Z7020 u116 116),Z2151,Z2151⟩,⟨(R u127 Z3254 127),(R Z7821 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z800,(R Z5356 u100 100),Z800,Z800⟩,⟨Z1555,Z6743,Z1555,Z1555⟩,⟨(R u127 Z2437 127),Z7308,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4107,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1004 84),(R Z5648 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6819 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2651,Z7547,Z2651,Z2651⟩⟩,⟨⟨Z483,Z4451,Z483,Z483⟩,⟨(R u7 Z1145 7),Z6010,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6895,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2897,Z7715,Z2897,Z2897⟩⟩,⟨⟨Z663,(R Z4724 u60 60),Z663,Z663⟩,⟨Z1339,(R Z6494 u28 28),Z1339,Z1339⟩,⟨Z2191,(R Z7097 u28 28),Z2191,Z2191⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z702,(R (R Z4993 u100 100) u107 107),Z702,Z702⟩,⟨Z1421,Z6614,Z1421,Z1421⟩,⟨(R u76 Z2284 76),Z7155,(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z194,Z3691,Z194,Z194⟩,⟨(R u65 Z856 65),(R Z5415 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1655 u95 95) u128 128),Z6763,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2498,(R Z7359 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z365 71),(R Z4268 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1051,(R Z5766 u60 60),Z1051,Z1051⟩,⟨Z1834,(R Z6844 u28 28),Z1834,Z1834⟩,⟨Z2735,(R Z7596 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z580 76),Z4571,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u84 Z1209 84),(R Z6134 u95 95),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2052 u38 38),(R Z6950 u95 95),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2956 121),(R Z7759 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z740 71),(R Z5213 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1438 84),(R Z6702 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2342 u125 125),(R Z7217 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z287,Z3818,Z287,Z287⟩,⟨(R u84 Z902 84),(R Z5497 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),Z6788,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z7416,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4319,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,(R Z5821 u60 60),Z1079,Z1079⟩,⟨(R u102 Z1905 102),Z6863,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2826,(R Z7633 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z596 76),Z4622,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1235,(R Z6310 u28 28),Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z6997 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),Z7798,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z784 u12 12),(R Z5308 u60 60),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u126 Z1530 126),Z6727,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2402,Z7275,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z316 7),Z4063,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z945 84),(R Z5575 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1762 u100 100),Z6807,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7481 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z467 76),Z4391,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1124 u118 118),Z5958,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6883 u116 116),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z2860 127),(R Z7671 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z638,Z4695,Z638,Z638⟩,⟨Z1288,(R Z6414 u95 95),Z1288,Z1288⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7046,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z7828 u116 116),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3637,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z804,Z5378,Z804,Z804⟩,⟨Z1564,Z6747,Z1564,Z1564⟩,⟨Z2454,Z7314,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z333 71),(R Z4116 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1013 84),(R Z5668 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1817 u107 107),Z6824,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2657,(R Z7559 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z491,(R Z4463 u60 60),Z491,Z491⟩,⟨(R u71 Z1158 71),Z6026,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z6899 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7734 u28 28) u95 95),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4935 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1355,Z6518,Z1355,Z1355⟩,⟨Z2197,(R Z7116 u116 116),Z2197,Z2197⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z707 7),(R Z5019 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1425 84),Z6630,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,(R Z7165 u116 116),Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3726,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z873,(R Z5449 u100 100),Z873,Z873⟩,⟨Z1659,(R Z6770 u95 95),Z1659,Z1659⟩,⟨(R Z2505 u128 128),(R Z7367 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4287,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1058,Z5775,Z1058,Z1058⟩,⟨Z1838,(R Z6848 u95 95),Z1838,Z1838⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7612,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4582 u60 60),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1217,Z6154,Z1217,Z1217⟩,⟨(R u102 Z2058 102),Z6964,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2963 121),(R Z7765 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z754 u95 95),(R Z5245 u60 60),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1461,Z6715,Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z7241,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u102 Z292 102),Z3824,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z906 84),Z5511,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1726,Z6792,Z1726,Z1726⟩,⟨(R u121 Z2551 121),(R Z7442 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5835 u60 60),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z1952 102),(R Z6867 u116 116),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2838,(R Z7645 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z603,(R Z4643 u60 60),Z603,Z603⟩,⟨(R u57 Z1248 57),Z6330,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z7004 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7802,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z790 76),Z5327,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u126 Z1539 126),Z6731,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2412,(R Z7290 u116 116),Z2412,Z2412⟩⟩,⟨⟨(R u71 Z320 71),Z4083,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z952 84),(R Z5592 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1770,Z6811,Z1770,Z1770⟩,⟨Z2619,(R Z7502 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z473,(R Z4413 u60 60),Z473,Z473⟩,⟨(R Z1128 u118 118),Z5978,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),Z6887,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2866 127),(R Z7690 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z647,(R Z4702 u60 60),Z647,Z647⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6442 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2177,(R Z7059 u95 95),Z2177,Z2177⟩,⟨Z3319,(R Z7835 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z817 1),(R Z5386 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1579 u63 63),Z6751,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2472,(R Z7323 u95 95),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z337 7),Z4204,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5678 u60 60) u100 100) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1822,(R Z6830 u95 95),Z1822,Z1822⟩,⟨(R Z2661 u116 116),Z7571,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4480 u100 100) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u71 Z1171 71),Z6058,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6918,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7743 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z681,(R Z4943 u107 107),Z681,Z681⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6542 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2207,(R Z7126 u116 116),Z2207,Z2207⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z716 7),(R Z5040 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1429 84),(R Z6646 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7172 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z887 u20 20),Z5469,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1678 1),(R Z6777 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2512 57),Z7378,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4295,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1067,(R Z5786 u60 60),Z1067,Z1067⟩,⟨(R Z1893 u38 38),(R Z6852 u95 95),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2761,(R Z7616 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z588 76),(R Z4594 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1222,Z6206,Z1222,Z1222⟩,⟨(R u102 Z2072 102),(R Z6973 u95 95),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7774 u95 95) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z768,(R (R Z5256 u60 60) u100 100),Z768,Z768⟩,⟨Z1478,Z6719,Z1478,Z1478⟩,⟨(R u126 Z2384 126),(R Z7254 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z3939 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z915,Z5545,Z915,Z915⟩,⟨(R Z1738 u38 38),(R Z6796 u28 28),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2564,(R Z7454 u95 95),Z2564,Z2564⟩⟩,⟨⟨Z450,Z4356,Z450,Z450⟩,⟨Z1104,(R Z5850 u60 60),Z1104,Z1104⟩,⟨(R u102 Z1959 102),(R Z6872 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2851 u63 63),(R Z7653 u95 95),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z625,Z4655,Z625,Z625⟩,⟨(R u121 Z1270 121),Z6358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u107 107),Z7016,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3205 126),(R Z7813 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3606,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z796 76),Z5348,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u126 Z1545 126),(R Z6738 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2427 u63 63),Z7300,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4098,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z998 84),(R Z5630 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1789,Z6815,Z1789,Z1789⟩,⟨Z2630,(R Z7513 u95 95),Z2630,Z2630⟩⟩,⟨⟨(R u76 Z479 76),Z4431,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u7 Z1137 7),(R Z5994 u95 95),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6891 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,(R Z7699 u95 95),Z2878,Z2878⟩⟩,⟨⟨Z652,(R Z4716 u60 60),Z652,Z652⟩,⟨Z1331,Z6462,Z1331,Z1331⟩,⟨Z2186,(R Z7073 u95 95),Z2186,Z2186⟩,⟨Z3325,(R Z7849 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,⟨(R u65 Z840 65),(R Z5395 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6755 u95 95),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z7334 u95 95),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z341 7),Z4236,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1025,(R (R Z5691 u60 60) u100 100),Z1025,Z1025⟩,⟨Z1826,Z6834,Z1826,Z1826⟩,⟨Z2665,(R (R Z7588 u28 28) u95 95),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4505 u60 60) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1184,Z6078,Z1184,Z1184⟩,⟨Z2030,Z6925,Z2030,Z2030⟩,⟨(R u57 Z2946 57),(R Z7749 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z687,Z4956,Z687,Z687⟩,⟨Z1376,(R Z6570 u95 95),Z1376,Z1376⟩,⟨Z2243,(R Z7141 u95 95),Z2243,Z2243⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z699,(R Z4979 u100 100),Z699,Z699⟩,⟨Z1391,Z6602,Z1391,Z1391⟩,⟨(R (R Z2267 u12 12) u60 60),Z7152,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3670,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u65 Z851 65),(R Z5406 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1646,Z6760,Z1646,Z1646⟩,⟨Z2487,(R Z7351 u116 116),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z362 71),Z4254,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,(R (R Z5705 u60 60) u100 100),Z1044,Z1044⟩,⟨Z1831,(R Z6841 u28 28),Z1831,Z1831⟩,⟨(R (R Z2691 u20 20) u60 60),(R Z7593 u28 28),(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z577 76),Z4558,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1203 u20 20),Z6114,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,Z6939,Z2048,Z2048⟩,⟨(R u121 Z2952 121),(R Z7754 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z725 7),(R Z5052 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1435 84),Z6686,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,Z7195,Z2334,Z2334⟩⟩,⟨⟨(R Z271 u38 38),Z3795,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z897,(R Z5492 u60 60),Z897,Z897⟩,⟨(R u65 Z1698 65),Z6785,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),(R Z7393 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4307 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1075,(R (R Z5809 u60 60) u107 107),Z1075,Z1075⟩,⟨(R u102 Z1900 102),Z6859,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7624,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4614 u60 60) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1227 84),Z6266,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),(R Z6990 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R (R Z7789 u95 95) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z780 u12 12),(R Z5296 u60 60),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6724,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u126 Z2393 126),(R Z7270 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4055,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z940 u20 20),Z5566,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1756 102),Z6802,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7470,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z461 u12 12),Z4371,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1114,(R Z5866 u60 60),Z1114,Z1114⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6879 u116 116),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z2856 127),Z7667,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z632,(R Z4686 u60 60),Z632,Z632⟩,⟨(R u121 Z1279 121),Z6386,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7029 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7823,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z801 76),(R Z5358 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1556,Z6744,Z1556,Z1556⟩,⟨(R u127 Z2441 127),Z7309,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4113 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1007 84),(R Z5650 u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1814 u100 100),(R Z6820 u95 95),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z7548,Z2652,Z2652⟩⟩,⟨⟨Z484,Z4452,Z484,Z484⟩,⟨(R u7 Z1146 7),Z6014,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6896,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7716 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4925 u100 100),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1340,Z6502,Z1340,Z1340⟩,⟨Z2194,Z7100,Z2194,Z2194⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z703,(R Z4995 u100 100),Z703,Z703⟩,⟨(R u84 Z1422 84),Z6618,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u76 Z2287 76),(R Z7156 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3692,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z859,Z5421,Z859,Z859⟩,⟨(R (R Z1656 u95 95) u128 128),Z6764,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R Z2501 u128 128),(R (R Z7360 u28 28) u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4274,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1053,Z5770,Z1053,Z1053⟩,⟨Z1835,(R Z6845 u28 28),Z1835,Z1835⟩,⟨Z2738,Z7605,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z581 76),Z4574,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1212,Z6138,Z1212,Z1212⟩,⟨(R Z2053 u38 38),Z6954,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2957 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z742 71),Z5218,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u76 Z1439 76),(R Z6710 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2344 u125 125),Z7220,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u102 Z288 102),Z3821,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z903 84),(R Z5501 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),Z6789,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z7418,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4330,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,(R Z5826 u60 60),Z1082,Z1082⟩,⟨Z1914,Z6864,Z1914,Z1914⟩,⟨Z2828,(R Z7634 u95 95),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z597 76),Z4623,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u57 Z1239 57),Z6318,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),(R Z6998 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7799,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z785 76),(R Z5310 u60 60),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u126 Z1533 126),Z6728,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2403,(R Z7276 u116 116),Z2403,Z2403⟩⟩,⟨⟨(R u7 Z317 7),Z4064,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z947 84),(R Z5579 u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,(R Z6808 u28 28),Z1765,Z1765⟩,⟨(R Z2611 u118 118),(R Z7484 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u76 Z469 76),Z4402,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1125 u118 118),Z5962,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6884,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2862 127),Z7672,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z641,Z4696,Z641,Z641⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6418,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2164,(R Z7051 u116 116),Z2164,Z2164⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z7829,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z808,(R Z5380 u60 60),Z808,Z808⟩,⟨Z1574,Z6748,Z1574,Z1574⟩,⟨Z2459,(R Z7318 u116 116),Z2459,Z2459⟩⟩,⟨⟨Z334,Z4196,Z334,Z334⟩,⟨(R u84 Z1017 84),(R (R Z5670 u60 60) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,Z6825,Z1819,Z1819⟩,⟨Z2658,(R Z7562 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z493,(R Z4464 u60 60),Z493,Z493⟩,⟨(R u71 Z1161 71),Z6030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6900,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,(R (R Z7735 u28 28) u95 95),Z2914,Z2914⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4937,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1358,(R Z6526 u116 116),Z1358,Z1358⟩,⟨Z2198,(R Z7118 u28 28),Z2198,Z2198⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z710 7),(R (R Z5027 u60 60) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u76 Z1426 76),Z6634,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,Z7167,Z2313,Z2313⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3727,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z882,(R (R Z5452 u60 60) u100 100),Z882,Z882⟩,⟨(R u1 Z1663 1),Z6772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),(R (R Z7368 u95 95) u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4291,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1060,(R Z5777 u60 60),Z1060,Z1060⟩,⟨(R Z1839 u164 164),(R Z6849 u95 95),(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7613,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4583 u60 60),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 Z1219 84),(R Z6162 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2059 102),Z6966,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7768 u28 28) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,(R Z5248 u100 100),Z758,Z758⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6716,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2377 126),(R Z7250 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u102 Z293 102),Z3854,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z908,(R Z5519 u60 60),Z908,Z908⟩,⟨Z1728,Z6793,Z1728,Z1728⟩,⟨Z2556,(R Z7446 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z436,Z4343,Z436,Z436⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5841 u60 60),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z1954 102),Z6868,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2848,(R Z7648 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z609,(R Z4644 u60 60),Z609,Z609⟩,⟨(R u57 Z1250 57),Z6334,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2119 121),(R (R Z7007 u95 95) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7806 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z791 76),(R Z5338 u60 60),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u126 Z1541 126),Z6732,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,Z7295,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z321 71),(R Z4086 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z958,(R (R Z5596 u60 60) u100 100),Z958,Z958⟩,⟨Z1773,Z6812,Z1773,Z1773⟩,⟨Z2620,(R Z7503 u95 95),Z2620,Z2620⟩⟩,⟨⟨Z476,(R Z4415 u60 60),Z476,Z476⟩,⟨Z1129,Z5982,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6888,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2868 127),(R Z7693 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z649,(R Z4703 u60 60),Z649,Z649⟩,⟨Z1320,Z6446,Z1320,Z1320⟩,⟨Z2180,Z7061,Z2180,Z2180⟩,⟨Z3321,(R Z7838 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3647,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z821 1),(R (R Z5388 u60 60) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1606,Z6752,Z1606,Z1606⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7325,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z338 7),Z4226,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5680 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1823,Z6831,Z1823,Z1823⟩,⟨(R Z2662 u116 116),Z7572,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z519,(R Z4485 u100 100),Z519,Z519⟩,⟨(R u71 Z1174 71),(R Z6062 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6920,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7744 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z683,Z4947,Z683,Z683⟩,⟨Z1369,(R Z6550 u28 28),Z1369,Z1369⟩,⟨Z2209,(R Z7130 u28 28),Z2209,Z2209⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z719 7),Z5042,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1431 84),Z6650,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7178 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z247,Z3752,Z247,Z247⟩,⟨(R u84 Z891 84),(R Z5471 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1689 65),Z6780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z7379,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4299,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1070,(R (R Z5794 u60 60) u107 107),Z1070,Z1070⟩,⟨(R Z1894 u38 38),(R (R Z6854 u95 95) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,Z7617,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z589 76),(R Z4595 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1223,Z6218,Z1223,Z1223⟩,⟨Z2076,Z6975,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7776 u95 95),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z773,Z5273,Z773,Z773⟩,⟨Z1481,Z6720,Z1481,Z1481⟩,⟨(R u126 Z2386 126),(R (R Z7255 u28 28) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3947,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z917,Z5547,Z917,Z917⟩,⟨(R u102 Z1743 102),(R Z6797 u95 95),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2570,(R (R Z7459 u95 95) u116 116),Z2570,Z2570⟩⟩,⟨⟨Z457,(R Z4361 u60 60),Z457,Z457⟩,⟨Z1105,(R Z5855 u60 60),Z1105,Z1105⟩,⟨(R u102 Z1961 102),Z6874,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2852,(R Z7654 u95 95),Z2852,Z2852⟩⟩,⟨⟨Z626,(R Z4666 u60 60),Z626,Z626⟩,⟨(R u121 Z1271 121),(R Z6362 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z7017,Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R Z7815 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z797 76),(R Z5350 u60 60),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u126 Z1546 126),Z6740,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,Z7301,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z326 71),Z4099,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z999 84),(R Z5636 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1790,(R Z6816 u116 116),Z1790,Z1790⟩,⟨Z2632,(R Z7520 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u76 Z480 76),(R Z4434 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u7 Z1139 7),Z5998,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z6892 u95 95),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2884,Z7705,Z2884,Z2884⟩⟩,⟨⟨Z653,(R Z4721 u60 60),Z653,Z653⟩,⟨Z1336,Z6466,Z1336,Z1336⟩,⟨Z2187,Z7075,Z2187,Z2187⟩,⟨Z3326,(R Z7851 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3663,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u65 Z843 65),Z5397,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6756,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7336,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4245 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1028,(R (R Z5696 u60 60) u100 100),Z1028,Z1028⟩,⟨Z1827,Z6835,Z1827,Z1827⟩,⟨Z2667,(R Z7589 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4506 u60 60) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1191,Z6082,Z1191,Z1191⟩,⟨Z2035,Z6926,Z2035,Z2035⟩,⟨(R u57 Z2947 57),(R Z7750 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,Z4962,Z689,Z689⟩,⟨Z1377,(R Z6574 u95 95),Z1377,Z1377⟩,⟨Z2244,(R (R Z7143 u95 95) u116 116),Z2244,Z2244⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z700,(R Z4989 u60 60),Z700,Z700⟩,⟨(R Z1392 u95 95),Z6606,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2268 u12 12) u60 60),Z7153,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3689,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u65 Z853 65),(R Z5410 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1649,Z6761,Z1649,Z1649⟩,⟨Z2489,(R Z7355 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z363 71),Z4256,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1046,(R Z5757 u107 107),Z1046,Z1046⟩,⟨Z1832,(R Z6842 u28 28),Z1832,Z1832⟩,⟨(R (R Z2692 u20 20) u60 60),(R Z7594 u28 28),(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z578 76),Z4559,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1205 u20 20),Z6126,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2049,Z6942,Z2049,Z2049⟩,⟨(R u121 Z2953 121),(R Z7755 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3447,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z733 71),(R Z5054 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u76 Z1436 76),Z6690,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2336,(R Z7200 u116 116),Z2336,Z2336⟩⟩,⟨⟨(R Z272 u38 38),Z3799,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z899,Z5494,Z899,Z899⟩,⟨(R u65 Z1700 65),Z6786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z7409 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4308 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,(R (R Z5812 u60 60) u107 107),Z1076,Z1076⟩,⟨(R u102 Z1902 102),(R Z6861 u116 116),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2771 u125 125),(R Z7625 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4615 u60 60) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1228,(R Z6286 u116 116),Z1228,Z1228⟩,⟨(R u57 Z2095 57),(R Z6994 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7792 u95 95) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z782,(R Z5301 u60 60),Z782,Z782⟩,⟨(R Z1498 u125 125),Z6725,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7273,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4059,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z942 u20 20),Z5568,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1757 102),(R Z6804 u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7471,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z462 u12 12),Z4383,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1116,(R Z5869 u60 60),Z1116,Z1116⟩,⟨(R u102 Z1972 102),Z6880,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2858,Z7668,Z2858,Z2858⟩⟩,⟨⟨Z635,(R Z4687 u60 60),Z635,Z635⟩,⟨(R u121 Z1280 121),(R Z6394 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7032 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R Z7825 u116 116),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨(R u76 Z802 76),(R (R Z5361 u60 60) u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1558,Z6745,Z1558,Z1558⟩,⟨(R u127 Z2443 127),(R Z7310 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4114 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),(R (R Z5663 u100 100) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6822,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2655,Z7549,Z2655,Z2655⟩⟩,⟨⟨Z485,Z4455,Z485,Z485⟩,⟨(R u7 Z1148 7),Z6018,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6897,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7725 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4932,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1341,Z6506,Z1341,Z1341⟩,⟨Z2195,Z7103,Z2195,Z2195⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z704,(R Z4996 u100 100),Z704,Z704⟩,⟨(R u76 Z1423 76),(R Z6622 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7161 u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3696,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,(R Z5429 u60 60),Z864,Z864⟩,⟨(R (R Z1657 u95 95) u128 128),Z6766,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R Z2503 u128 128),(R Z7363 u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4275,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1054,(R Z5772 u60 60),Z1054,Z1054⟩,⟨Z1836,(R (R Z6846 u28 28) u116 116),Z1836,Z1836⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7607,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z582 76),Z4575,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 Z1213 84),Z6142,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2054 u38 38),(R Z6957 u116 116),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2961 121),(R Z7763 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z746 71),(R Z5220 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6713,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2345 u125 125),Z7231,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u102 Z289 102),Z3822,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z904 84),(R Z5504 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,Z6790,Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z7421 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4332,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,(R Z5830 u60 60),Z1088,Z1088⟩,⟨Z1923,Z6865,Z1923,Z1923⟩,⟨Z2831,(R Z7641 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z598 76),Z4631,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u57 Z1242 57),Z6322,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7800,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z787,Z5314,Z787,Z787⟩,⟨(R u126 Z1535 126),(R Z6729 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2406,(R Z7285 u116 116),Z2406,Z2406⟩⟩,⟨⟨(R u71 Z318 71),Z4067,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z948 84),(R Z5582 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1767,(R Z6809 u95 95),Z1767,Z1767⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7491 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z470 76),Z4403,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1126 u118 118),Z5970,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6885,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2864,(R Z7680 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z644,Z4700,Z644,Z644⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6422,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2171,Z7056,Z2171,Z2171⟩,⟨Z3317,(R Z7830 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,(R Z5384 u107 107),Z811,Z811⟩,⟨(R Z1577 u63 63),Z6749,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2461,Z7320,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z335 7),Z4200,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5673 u100 100) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1820,Z6828,Z1820,Z1820⟩,⟨Z2659,Z7567,Z2659,Z2659⟩⟩,⟨⟨(R Z514 u12 12),(R Z4474 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u71 Z1165 71),Z6046,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6910,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z7739 u28 28) u95 95) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z679,Z4938,Z679,Z679⟩,⟨Z1359,(R (R Z6534 u28 28) u95 95),Z1359,Z1359⟩,⟨Z2204,Z7121,Z2204,Z2204⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z713 7),(R Z5034 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1427,Z6638,Z1427,Z1427⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7168 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3729,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z884,Z5465,Z884,Z884⟩,⟨(R u1 Z1666 1),Z6773,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z7370,Z2507,Z2507⟩⟩,⟨⟨Z386,Z4292,Z386,Z386⟩,⟨Z1062,(R Z5781 u60 60),Z1062,Z1062⟩,⟨Z1871,(R Z6850 u95 95),Z1871,Z1871⟩,⟨Z2757,Z7614,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z586 76),(R Z4584 u60 60),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u84 Z1220 84),(R Z6194 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2070 102),(R Z6969 u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7769 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z761,(R Z5250 u100 100),Z761,Z761⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6717,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2380 126),(R Z7251 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨Z909,(R Z5525 u100 100),Z909,Z909⟩,⟨(R Z1734 u38 38),Z6794,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2560,(R Z7450 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z440,Z4344,Z440,Z440⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5845 u60 60),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u102 Z1955 102),Z6869,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2849 u63 63),(R (R Z7650 u28 28) u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z620,Z4651,Z620,Z620⟩,⟨(R u121 Z1265 121),(R Z6342 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z7009,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u128 128),Z7808,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3548,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z794,(R Z5343 u107 107),Z794,Z794⟩,⟨(R u126 Z1542 126),Z6733,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2425 u63 63),(R Z7297 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4091,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z969,(R Z5615 u60 60),Z969,Z969⟩,⟨Z1787,Z6813,Z1787,Z1787⟩,⟨Z2623,Z7505,Z2623,Z2623⟩⟩,⟨⟨(R u76 Z477 76),(R Z4416 u60 60),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u7 Z1132 7),Z5986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6889,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2869 127),(R (R Z7695 u28 28) u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z650,(R Z4704 u60 60),Z650,Z650⟩,⟨Z1322,Z6450,Z1322,Z1322⟩,⟨Z2183,Z7064,Z2183,Z2183⟩,⟨Z3322,(R Z7844 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3649,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),Z5391,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z6753,Z1614,Z1614⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7332,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z339 7),Z4227,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5685 u60 60) u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1824,Z6832,Z1824,Z1824⟩,⟨(R Z2663 u116 116),Z7577,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4486 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1177 u95 95),Z6070,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u71 Z2022 71),(R Z6922 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z7746 u28 28) u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z684,Z4948,Z684,Z684⟩,⟨Z1370,(R Z6554 u28 28),Z1370,Z1370⟩,⟨(R Z2210 u171 171),(R (R Z7135 u28 28) u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z720 7),Z5043,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u76 Z1432 76),Z6654,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2325,(R Z7179 u95 95),Z2325,Z2325⟩⟩,⟨⟨Z268,Z3754,Z268,Z268⟩,⟨(R u84 Z892 84),(R (R Z5479 u60 60) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),Z6782,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z7380,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4304,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1072,(R Z5798 u107 107),Z1072,Z1072⟩,⟨Z1897,Z6856,Z1897,Z1897⟩,⟨(R (R Z2766 u118 118) u125 125),Z7618,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4600 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1224,(R Z6226 u116 116),Z1224,Z1224⟩,⟨(R Z2081 u100 100),Z6976,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3018,(R Z7777 u95 95),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,(R Z5275 u60 60),Z774,Z774⟩,⟨Z1490,(R Z6721 u28 28),Z1490,Z1490⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7262 u95 95),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z928,(R Z5549 u60 60),Z928,Z928⟩,⟨(R u102 Z1744 102),Z6798,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2576,Z7461,Z2576,Z2576⟩⟩,⟨⟨Z458,(R Z4362 u60 60),Z458,Z458⟩,⟨Z1107,(R Z5858 u60 60),Z1107,Z1107⟩,⟨(R u102 Z1963 102),Z6875,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2853 127),Z7660,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z628,(R Z4667 u60 60),Z628,Z628⟩,⟨(R u121 Z1274 121),Z6370,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,Z7018,Z2140,Z2140⟩,⟨(R u126 Z3209 126),(R Z7817 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z798,(R (R Z5354 u100 100) u107 107),Z798,Z798⟩,⟨Z1547,Z6741,Z1547,Z1547⟩,⟨(R u127 Z2430 127),Z7303,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4102,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1001 84),(R Z5641 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,Z6817,Z1791,Z1791⟩,⟨(R Z2634 u179 179),(R Z7527 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u76 Z481 76),Z4447,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u7 Z1141 7),Z6002,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6893,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,(R Z7710 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z654,(R Z4722 u60 60),Z654,Z654⟩,⟨Z1337,Z6474,Z1337,Z1337⟩,⟨Z2188,Z7078,Z2188,Z2188⟩,Z3327⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3665,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u65 Z845 65),Z5399,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6757,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2482,Z7337,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z343 7),(R Z4246 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1032,(R Z5698 u100 100),Z1032,Z1032⟩,⟨Z1828,(R Z6837 u116 116),Z1828,Z1828⟩,⟨Z2669,(R Z7590 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4508 u60 60) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1196,Z6086,Z1196,Z1196⟩,⟨Z2036,Z6928,Z2036,Z2036⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7751 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z692,(R Z4964 u60 60),Z692,Z692⟩,⟨(R Z1388 u95 95),(R Z6582 u95 95),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2247,Z7145,Z2247,Z2247⟩,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42786 ok42786)
