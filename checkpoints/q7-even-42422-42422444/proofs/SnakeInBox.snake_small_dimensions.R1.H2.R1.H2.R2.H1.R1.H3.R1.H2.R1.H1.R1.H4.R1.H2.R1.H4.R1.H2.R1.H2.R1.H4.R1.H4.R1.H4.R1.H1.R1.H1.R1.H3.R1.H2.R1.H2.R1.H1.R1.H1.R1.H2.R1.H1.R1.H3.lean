import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21169 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848890023739420) (lf 155653) (lf 155653)) (node (lf 12282405043) (lf 126456722931776) (lf 12282405043) (lf 12282405043)) (node (lf 17248821457) (lf 138002668585030) (lf 17248821457) (lf 17248821457)) (lf 3342673)) (node (node (lf 1140957193) (lf 8486529189186280128556) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028272) (lf 123159932829786) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438324303) (lf 792710504392294412) (lf 69826438324303) (lf 69826438324303)) (lf 981870486713761803)) (node (node (lf 15101075613) (lf 864791188308705334) (lf 15101075613) (lf 15101075613)) (node (lf 99740291233317385788735498) (lf 1130511268005314572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2089211) (lf 1044936279760633894) (lf 2089211) (lf 2089211)) (lf 1035913683047514136)) (node (node (lf 12416589961) (lf 954868679756480570) (lf 12416589961) (lf 12416589961)) (node (lf 186922681647172) (lf 1103478676869480486) (lf 186922681647172) (lf 186922681647172)) (lf 3522841) (lf 117654858416152))) (node (node (node (lf 2483101701) (lf 126454307012636) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424645268) (lf 1035953265466703944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 128108474425509) (lf 1130534363923857512) (lf 128108474425509) (lf 128108474425509)) (lf 3277151)) (node (node (lf 46732801122323) (lf 8486322028001467220020) (lf 46732801122323) (lf 46732801122323)) (node (lf 13624713411) (lf 9371981942711529554020) (lf 13624713411) (lf 13624713411)) (node (lf 2007267) (lf 6494019607249497178132) (lf 2007267) (lf 2007267)) (lf 1144013269854748683)) (node (node (lf 55528894341157) (lf 7896071254737473241142) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082885) (lf 1130531059751780372) (lf 114912724082885) (lf 114912724082885)) (node (lf 1720444884563509310) (lf 107764488323140) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 963869282075574296)) (node (node (lf 90068884532267569981440010) (lf 1117009263874179130) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16711868629) (lf 138001058709546) (lf 16711868629) (lf 16711868629)) (lf 3227943) (lf 126450951569432))) (node (node (node (lf 13221798021) (lf 8412535047308448284716) (lf 13221798021) (lf 13221798021)) (node (lf 106115288719541) (lf 8486529206778466173004) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108016365787996386) (lf 936849886690279432) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3506547)) (node (node (lf 954848892909928580) (lf 9150449850652492824628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182403) (lf 1103472077786349576) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007221) (lf 936830091722801172) (lf 2007221) (lf 2007221)) (lf 981901273039798283)) (node (node (lf 99517413499013) (lf 9371864823832450269238) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731143) (lf 134705744510998) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 114354578571326) (lf 3318163) (lf 3318163)) (lf 1144014369366392856)) (node (node (lf 97318390292621) (lf 1144039658134208570) (lf 97318390292621) (lf 97318390292621)) (node (lf 1126020867820241098) (lf 1103496269726875696) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3359035) (lf 8043591149838238384156))) (node (node (node (lf 614411) (lf 963864884029227052) (lf 614411) (lf 614411)) (node (lf 12953559221) (lf 126458065109076) (lf 12953559221) (lf 12953559221)) (node (lf 7449960523) (lf 6051198665889813790732) (lf 7449960523) (lf 7449960523)) (lf 3506559)) (node (node (lf 10404369013426299748362) (lf 9150548929844295155764) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 98531217821735768159698950) (lf 1103496267042521096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114783975) (lf 936859778536783898) (lf 17114783975) (lf 17114783975)) (lf 15301640199)) (node (node (lf 11879637157) (lf 123157516910646) (lf 11879637157) (lf 11879637157)) (node (lf 6107603027) (lf 1130496975964553252) (lf 6107603027) (lf 6107603027)) (lf 3326221) (lf 589848)) (node (node (lf 7449468971) (lf 116561118134336) (lf 7449468971) (lf 7449468971)) (node (lf 53332690001999) (lf 138004682702958) (lf 53332690001999) (lf 53332690001999)) (lf 3359043) (lf 1026906483658801180)))) (node (node (node (node (lf 548899) (lf 8486466129995403804700) (lf 548899) (lf 548899)) (node (lf 12282388627) (lf 1144019866924957760) (lf 12282388627) (lf 12282388627)) (node (lf 7181459523) (lf 138004682096710) (lf 7181459523) (lf 7181459523)) (lf 3473749)) (node (node (lf 5435957257) (lf 126455380754476) (lf 5435957257) (lf 5435957257)) (node (lf 12953559217) (lf 9371981937213971415130) (lf 12953559217) (lf 12953559217)) (node (lf 2081007) (lf 101164465569804) (lf 2081007) (lf 2081007)) (lf 1116978477548142603)) (node (node (lf 2885984291) (lf 963870381587251254) (lf 2885984291) (lf 2885984291)) (node (lf 14631403723) (lf 137998105296908) (lf 14631403723) (lf 14631403723)) (node (lf 2056381) (lf 101166478835754) (lf 2056381) (lf 2056381)) (lf 1144000075715018776)) (node (node (lf 828759099600830600) (lf 1026926274868150330) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 186922681532436) (lf 137999849865254) (lf 186922681532436) (lf 186922681532436)) (lf 3277083) (lf 1026940568519524376))) (node (node (node (lf 4630618117) (lf 139648446742556) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 15435874376) (lf 65424633159703) (lf 65424633159703)) (node (lf 1099005867797004452) (lf 828743704423596040) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408225)) (node (node (lf 29138736029701) (lf 864790088797077556) (lf 29138736029701) (lf 29138736029701)) (node (lf 15235375299) (lf 136354743648356) (lf 15235375299) (lf 15235375299)) (node (lf 2023635) (lf 101165002375188) (lf 2023635) (lf 2023635)) (lf 12214255627)) (node (node (lf 11611185315) (lf 8486367065097252634678) (lf 11611185315) (lf 11611185315)) (node (lf 121509793800333) (lf 137999849668630) (lf 121509793800333) (lf 121509793800333)) (node (lf 140754603163886) (lf 12348801094) (lf 140754603163886) (lf 140754603163886)) (lf 12080021528)) (node (node (lf 1400994) (lf 1144031961552699450) (lf 1400994) (lf 1400994)) (node (lf 15034138836) (lf 1130514568553513002) (lf 15034138836) (lf 15034138836)) (lf 3244331) (lf 16643981336))) (node (node (node (lf 581639) (lf 864785690750566444) (lf 581639) (lf 581639)) (node (lf 16711622839) (lf 13691076684) (lf 16711622839) (lf 16711622839)) (node (lf 1108016365787996326) (lf 882780298319216648) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3424633)) (node (node (lf 47830433718291) (lf 1116991671688036404) (lf 47830433718291) (lf 47830433718291)) (node (lf 125908377182341) (lf 1130496974085505032) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121147479) (lf 101166210138134) (lf 8121147479) (lf 8121147479)) (lf 1117009263874179083)) (node (node (lf 8412526040113556504708) (lf 8043744286519220420662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750395977) (lf 138000118136858) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 1044949469739221054) (lf 3514795) (lf 3514795)) (lf 136347495383064)) (node (node (lf 103915460010125) (lf 868410) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832853205) (lf 1130534360165761072) (lf 14832853205) (lf 14832853205)) (lf 3506491) (lf 98966515908636))) (node (node (node (lf 81000833945388945089052676) (lf 8412634126500250615852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685058205) (lf 139652204838996) (lf 12685058205) (lf 12685058205)) (node (lf 61030076604459) (lf 666609714825691148) (lf 61030076604459) (lf 61030076604459)) (lf 100059182202891)) (node (node (lf 156132597514260) (lf 9371927873127721943092) (lf 156132597514260) (lf 156132597514260)) (node (lf 57729796874311) (lf 1130531058946473992) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781943) (lf 765702100767555620) (lf 16577781943) (lf 16577781943)) (lf 16643981323)) (node (node (lf 12416589991) (lf 9371972910223507357750) (lf 12416589991) (lf 12416589991)) (node (lf 5839151123) (lf 138001058660388) (lf 5839151123) (lf 5839151123)) (lf 3260687) (lf 13690830872)) (node (node (lf 1450033) (lf 963875880487796800) (lf 1450033) (lf 1450033)) (node (lf 69825364451407) (lf 138002668585022) (lf 69825364451407) (lf 69825364451407)) (lf 3162439) (lf 8043645193033766928412)))) (node (node (node (node (lf 1597573) (lf 8412697168098940895260) (lf 1597573) (lf 1597573)) (node (lf 169328347856916) (lf 112157300195400) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504007363) (lf 1130531063375659082) (lf 15504007363) (lf 15504007363)) (lf 3408215)) (node (node (lf 1812111379) (lf 136350985551916) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620096901296) (lf 136354072559706) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 974931) (lf 81368558256148) (lf 974931) (lf 974931)) (lf 918833285130780683)) (node (node (lf 12013838499) (lf 1035927976698921014) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 1103472078591655956) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007261) (lf 107764488110142) (lf 2007261) (lf 2007261)) (lf 94565113888792)) (node (node (lf 1044936280432230536) (lf 589882) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1761367) (lf 1130514568285077542) (lf 1761367) (lf 1761367)) (lf 3391773) (lf 1035951066443415576))) (node (node (node (lf 10000343173) (lf 810742498040643628) (lf 10000343173) (lf 10000343173)) (node (lf 11437512780695877238806) (lf 17046683720) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1892455) (lf 8781316786604770230280) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 99516339626131) (lf 1116991671687921716) (lf 99516339626131) (lf 99516339626131)) (node (lf 55530505183301) (lf 139653412798566) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056371) (lf 101165002637332) (lf 2056371) (lf 2056371)) (lf 117653516009483)) (node (node (lf 125905692565667) (lf 9371810780636921724982) (lf 125905692565667) (lf 125905692565667)) (node (lf 990906280989720716) (lf 16845832214) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17249018081) (lf 114361558089808) (lf 17249018081) (lf 17249018081)) (lf 864791188308672536)) (node (node (lf 3288703019) (lf 119853881704506) (lf 3288703019) (lf 3288703019)) (node (lf 16644833492) (lf 1130534359763107882) (lf 16644833492) (lf 16644833492)) (lf 3244337) (lf 774704902646890524))) (node (node (node (lf 9739988966106397196292) (lf 11543199788) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16711688377) (lf 8043744303011894837332) (lf 16711688377) (lf 16711688377)) (node (lf 57731273498697) (lf 882780298453483528) (lf 57731273498697) (lf 57731273498697)) (lf 3539321)) (node (node (lf 10256777044238822162438) (lf 9150503893848021368884) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1026937276495052932) (lf 138001058430984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523800631) (lf 114361557975062) (lf 8523800631) (lf 8523800631)) (lf 14362001419)) (node (node (lf 10846928735012479320070) (lf 9371909859828724056118) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396576851988690042896) (lf 138001863180314) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227913) (lf 8560226106682844512324) (lf 3227913) (lf 3227913)) (lf 1035933474257109016)) (node (node (lf 846771849111306380) (lf 17046683706) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101305037) (lf 138001864130628) (lf 15101305037) (lf 15101305037)) (lf 3309887) (lf 7822239228152575868956))) (node (node (node (lf 112711552835717) (lf 9150503889449974857772) (lf 112711552835717) (lf 112711552835717)) (node (lf 69823350956091) (lf 123159664394326) (lf 69823350956091) (lf 69823350956091)) (node (lf 876589) (lf 666609716973174796) (lf 876589) (lf 876589)) (lf 119852807421963)) (node (node (lf 10537312397) (lf 9150611980239078457396) (lf 10537312397) (lf 10537312397)) (node (lf 44535120437257) (lf 1103472078054785036) (lf 44535120437257) (lf 44535120437257)) (node (lf 206716307161192) (lf 936849888569327652) (lf 206716307161192) (lf 206716307161192)) (lf 85765799510040)) (node (node (lf 15637880999) (lf 12214681654) (lf 15637880999) (lf 15637880999)) (node (lf 14295916691) (lf 134701180829732) (lf 14295916691) (lf 14295916691)) (lf 3195157) (lf 1026937269984591896)) (node (node (lf 1369129474381430800) (lf 119859653066816) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1843297) (lf 134703328313412) (lf 1843297) (lf 1843297)) (lf 3293511) (lf 954848888547246108)))) (node (node (node (node (lf 106663500726404) (lf 1026906484061798428) (lf 106663500726404) (lf 106663500726404)) (node (lf 9002857885867424759972) (lf 117654858416200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6778806309) (lf 1130534362313244752) (lf 6778806309) (lf 6778806309)) (lf 3391835)) (node (node (lf 115460667506835) (lf 7822239241346715402292) (lf 115460667506835) (lf 115460667506835)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (node (lf 679987) (lf 828752501322055700) (lf 679987) (lf 679987)) (lf 1026919677798285323)) (node (node (lf 15235113123) (lf 1144014369366425654) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 1103489670777962516) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089087) (lf 130854232637502) (lf 2089087) (lf 2089087)) (lf 819754091852234776)) (node (node (lf 58827831877675) (lf 13690830906) (lf 58827831877675) (lf 58827831877675)) (node (lf 12618104419007622332438) (lf 1130531060959739942) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195173) (lf 125351439925272))) (node (node (node (lf 11074117765) (lf 819749694074175532) (lf 11074117765) (lf 11074117765)) (node (lf 135252279746738) (lf 8412679180088710447180) (lf 135252279746738) (lf 135252279746738)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 117108525670533) (lf 8412580087702768582708) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681079912863791333380) (lf 139654620758136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224480056518695862450) (lf 81370169196564) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12885426187)) (node (node (lf 15369347237) (lf 1144014369366540342) (lf 15369347237) (lf 15369347237)) (node (lf 5302214727) (lf 16844898326) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 107756837699646) (lf 3187075) (lf 3187075)) (lf 1035927976698888216)) (node (node (lf 3288703013) (lf 15033172026) (lf 3288703013) (lf 3288703013)) (node (lf 1558297154224275530) (lf 1103489672657010736) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506485) (lf 94568469331996))) (node (node (node (lf 1122436) (lf 864785693569187884) (lf 1122436) (lf 1122436)) (node (lf 1414164371814629402) (lf 9371927890719907987540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15638257893) (lf 1044909887320539144) (lf 15638257893) (lf 15638257893)) (lf 3359103)) (node (node (lf 153933305774088) (lf 116560312827956) (lf 153933305774088) (lf 153933305774088)) (node (lf 56630687899719) (lf 134699301781512) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114800375) (lf 1044949469739221014) (lf 17114800375) (lf 17114800375)) (lf 119853881704459)) (node (node (lf 12282290339) (lf 981884781439172662) (lf 12282290339) (lf 12282290339)) (node (lf 1712332) (lf 16845094938) (lf 1712332) (lf 1712332)) (lf 3178765) (lf 1144019866924613656)) (node (node (lf 4228259887) (lf 1144019866924679232) (lf 4228259887) (lf 4228259887)) (node (lf 14832738461) (lf 134704134553680) (lf 14832738461) (lf 14832738461)) (lf 3440961) (lf 100066027552796))) (node (node (node (lf 112161729912964) (lf 9371900847131911159852) (lf 112161729912964) (lf 112161729912964)) (node (lf 11732696719620923932718) (lf 9371981935014948159574) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999)) (lf 810733698323546123)) (node (node (lf 990895282651824268) (lf 12080463924) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12101532526851584983048) (lf 1130496974353940492) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17249018089) (lf 101166210400294) (lf 17249018089) (lf 17249018089)) (lf 954848888546885656)) (node (node (lf 15637815461) (lf 139650191573046) (lf 15637815461) (lf 15637815461)) (node (lf 14698569923) (lf 137999715909668) (lf 14698569923) (lf 14698569923)) (lf 3277079) (lf 1117009263874179096)) (node (node (lf 3959857203) (lf 1026926275271098432) (lf 3959857203) (lf 3959857203)) (node (lf 15101305041) (lf 1103509465208782916) (lf 15101305041) (lf 15101305041)) (lf 3342667) (lf 112160655638556))))) (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (node (lf 12148170915) (lf 9371981922920320254016) (lf 12148170915) (lf 12148170915)) (node (lf 1859683) (lf 16845094982) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 3288473613) (lf 1026915280154820652) (lf 3288473613) (lf 3288473613)) (node (lf 175926223028272) (lf 8486529214475047567450) (lf 175926223028272) (lf 175926223028272)) (node (lf 17047609574) (lf 7674638245168773726220) (lf 17047609574) (lf 17047609574)) (lf 1026906483658555403)) (node (node (lf 15033958556) (lf 100060390441014) (lf 15033958556) (lf 15033958556)) (node (lf 120410282221763) (lf 137998105100300) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056411) (lf 1071957877524906022) (lf 2056411) (lf 2056411)) (lf 85769020735512)) (node (node (lf 15637881009) (lf 963875879145439290) (lf 15637881009) (lf 15637881009)) (node (lf 186922681647124) (lf 1130500274633703462) (lf 186922681647124) (lf 186922681647124)) (lf 3162395) (lf 14362001432))) (node (node (node (lf 4630585349) (lf 10469851164) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 125351439925320) (lf 1499191) (lf 1499191)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 15944596496389) (lf 819754095341912116) (lf 15944596496389) (lf 15944596496389)) (node (lf 14161584323) (lf 15301689444) (lf 14161584323) (lf 14161584323)) (node (lf 2007219) (lf 828759098391920660) (lf 2007219) (lf 2007219)) (lf 100059450884107)) (node (node (lf 55528894275589) (lf 8043645207327418089526) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082829) (lf 1130534358286712852) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153061709118619886) (lf 1044942878038360132) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1026919677798285336)) (node (node (lf 11544125602) (lf 1144030862041055290) (lf 11544125602) (lf 11544125602)) (node (lf 16711950551) (lf 138000118300714) (lf 16711950551) (lf 16711950551)) (lf 3309863) (lf 15435874328))) (node (node (node (lf 73735) (lf 819749697295401004) (lf 73735) (lf 73735)) (node (lf 12416639157) (lf 1026932872340865100) (lf 12416639157) (lf 12416639157)) (node (lf 9076870068535266394278) (lf 101164197330952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619)) (node (node (lf 954862087519248530) (lf 9371810779537410097204) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 125908377247941) (lf 1130493675550572552) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023543) (lf 1044916484390305812) (lf 2023543) (lf 2023543)) (lf 116555346771979)) (node (node (lf 125906229502117) (lf 8043735279319965663286) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 138004682096662) (lf 7449862223) (lf 7449862223)) (node (lf 3326211) (lf 6308806718) (lf 3326211) (lf 3326211)) (lf 105557411708952)) (node (node (lf 103915460059277) (lf 126450951569466) (lf 103915460059277) (lf 103915460059277)) (node (lf 137453719216338) (lf 138000521216048) (lf 137453719216338) (lf 137453719216338)) (lf 3391803) (lf 8412526031313100505116))) (node (node (node (lf 1155085) (lf 94565114118188) (lf 1155085) (lf 1155085)) (node (lf 12953559213) (lf 9371981933915436531796) (lf 12953559213) (lf 12953559213)) (node (lf 7449960491) (lf 6124985642184786214924) (lf 7449960491) (lf 7449960491)) (lf 3539327)) (node (node (lf 1286173) (lf 9371909858729212428340) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 1130517864806744072) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114783959) (lf 114355518177306) (lf 17114783959) (lf 17114783959)) (lf 1117018059967332363)) (node (node (lf 12416508069) (lf 9371954895824997842998) (lf 12416508069) (lf 12416508069)) (node (lf 5704933443) (lf 1103478676735262756) (lf 5704933443) (lf 5704933443)) (lf 3162383) (lf 954875276826345496)) (node (node (lf 4228243495) (lf 9150539929242110165056) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701911) (lf 138001863180350) (lf 69825498701911) (lf 69825498701911)) (lf 3178821) (lf 10469457948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856089278496796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819754100241744018) (lf 136352327729216) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15504023779) (lf 1103496271471706186) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 5436219409) (lf 11543593004) (lf 5436219409) (lf 5436219409)) (node (lf 12953526449) (lf 14630600794) (lf 12953526449) (lf 12953526449)) (node (lf 17047609574) (lf 909828289194442764) (lf 17047609574) (lf 17047609574)) (lf 94561892663307)) (node (node (lf 2886000675) (lf 981884780365168694) (lf 2886000675) (lf 2886000675)) (node (lf 119860459299010) (lf 1103509461450686476) (lf 119860459299010) (lf 119860459299010)) (node (lf 2105589) (lf 1071957877793341482) (lf 2105589) (lf 2105589)) (lf 810742494416699416)) (node (node (lf 1044936280432230564) (lf 1035933474257109050) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14295916741) (lf 1103489671985922086) (lf 14295916741) (lf 14295916741)) (lf 3293467) (lf 14630469656))) (node (node (node (lf 2483200005) (lf 810742495758942252) (lf 2483200005) (lf 2483200005)) (node (lf 11437260579116744491030) (lf 868424) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003056068993060733092) (lf 666607515802435592) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440993)) (node (node (lf 46732801155093) (lf 954862082686664756) (lf 46732801155093) (lf 46732801155093)) (node (lf 1613893) (lf 139653278580836) (lf 1613893) (lf 1613893)) (node (lf 2023603) (lf 882806691967041556) (lf 2023603) (lf 2023603)) (lf 1144014369366392843)) (node (node (lf 12148056227) (lf 864791191127326774) (lf 12148056227) (lf 12148056227)) (node (lf 990906280989769924) (lf 138000118136854) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17249067257) (lf 127555697705030) (lf 17249067257) (lf 17249067257)) (lf 1116991671687872536)) (node (node (lf 1417261) (lf 1008926169741606970) (lf 1417261) (lf 1417261)) (node (lf 136354475983060) (lf 1130517867088445482) (lf 136354475983060) (lf 136354475983060)) (lf 3309867) (lf 17046683672))) (node (node (node (lf 1122313) (lf 981879282807029804) (lf 1122313) (lf 1122313)) (node (lf 12953526453) (lf 1117004865827848268) (lf 12953526453) (lf 12953526453)) (node (lf 1108016365720846502) (lf 74771488817160) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)) (node (node (lf 47832447000599) (lf 8412634130898297126964) (lf 47832447000599) (lf 47832447000599)) (node (lf 1026937276964839618) (lf 1103478674856214536) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121147447) (lf 101166478606358) (lf 8121147447) (lf 8121147447)) (lf 1144030862041055243)) (node (node (lf 1368103) (lf 8486466144289054965814) (lf 1368103) (lf 1368103)) (node (lf 44535388905489) (lf 138000520839194) (lf 44535388905489) (lf 44535388905489)) (node (lf 3383707) (lf 127550328913982) (lf 3383707) (lf 3383707)) (lf 139646432919576)) (node (node (lf 846773498580123812) (lf 136347495776314) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14832853197) (lf 16443179070) (lf 14832853197) (lf 14832853197)) (lf 3522875) (lf 9150395794262824747036))) (node (node (node (lf 81000834017446539126980612) (lf 8486421102795223040044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992669) (lf 981902373625217110) (lf 12684992669) (lf 12684992669)) (node (lf 13355938164155175485482) (lf 7231790286609372577804) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3892510731)) (node (node (lf 156132597514252) (lf 123157382692916) (lf 156132597514252) (lf 156132597514252)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577650871) (lf 828759099465662500) (lf 16577650871) (lf 16577650871)) (lf 17046683659)) (node (node (lf 11879637129) (lf 1035927976967716918) (lf 11879637129) (lf 11879637129)) (node (lf 14430150867) (lf 137999715647524) (lf 14430150867) (lf 14430150867)) (lf 3293455) (lf 1117004865827602456)) (node (node (lf 35737416622125) (lf 117660629778496) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825364418639) (lf 16845094974) (lf 69825364418639) (lf 69825364418639)) (lf 3211591) (lf 864776897476165660)))) (node (node (node (node (lf 1335443) (lf 8486484144393913319452) (lf 1335443) (lf 1335443)) (node (lf 169328347742228) (lf 13690830920) (lf 169328347742228) (lf 169328347742228)) (node (lf 15504007331) (lf 1130534361910591562) (lf 15504007331) (lf 15504007331)) (lf 3424599)) (node (node (lf 1812127763) (lf 139649520484396) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 139652607492186) (lf 1597507) (lf 1597507)) (node (lf 974899) (lf 936830091722407956) (lf 974899) (lf 974899)) (lf 954862082686615563)) (node (node (lf 15235063971) (lf 100062672142390) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1130496974890811412) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007229) (lf 12348604478) (lf 2007229) (lf 2007229)) (lf 11543085080)) (node (node (lf 1044936280432214152) (lf 136347495497786) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 52232641372183) (lf 1103496269055787046) (lf 52232641372183) (lf 52232641372183)) (lf 3440925) (lf 15033171992))) (node (node (node (lf 11074084997) (lf 98967589650476) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503480342) (lf 1144050653250650184) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 61029942616135) (lf 74771488489480) (lf 61029942616135) (lf 61029942616135)) (lf 3391851)) (node (node (lf 117108525670547) (lf 1144013269854797876) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042054213) (lf 9372063008604333998182) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859795) (lf 1044936278552674324) (lf 1859795) (lf 1859795)) (lf 119852807700491)) (node (node (lf 125906229436579) (lf 100062672257078) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436465223) (lf 16844832790) (lf 5436465223) (lf 5436465223)) (node (lf 17249018049) (lf 1044949475108126800) (lf 17249018049) (lf 17249018049)) (lf 954863182198259736)) (node (node (lf 24741897609229) (lf 14630469690) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 134702523875376) (lf 1794139) (lf 1794139)) (lf 3375413) (lf 7822194192156302082076))) (node (node (node (lf 79791760533807327459983364) (lf 1144008871808286764) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1116998273120780468) (lf 117661971955796) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66527500755017) (lf 7674728314962298044424) (lf 66527500755017) (lf 66527500755017)) (lf 3187075)) (node (node (lf 13745439023113) (lf 8412670159695316156468) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 137997836599304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798679) (lf 12348801046) (lf 7986798679) (lf 7986798679)) (lf 1144031961552699403)) (node (node (lf 10847144907794593103878) (lf 8265123229802647207990) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396644407632502292496) (lf 16844898330) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3260681) (lf 1044949469739221062) (lf 3260681) (lf 3260681)) (lf 105560230330392)) (node (node (lf 846773498580074636) (lf 1144050653250650170) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101304989) (lf 16443179078) (lf 15101304989) (lf 15101304989)) (lf 3350935) (lf 8043600157037493141532))) (node (node (node (lf 112711552966797) (lf 9371864818334892130348) (lf 112711552966797) (lf 112711552966797)) (node (lf 69823350956087) (lf 8486529212276024311894) (lf 69823350956087) (lf 69823350956087)) (node (lf 827469) (lf 8559955859918876213260) (lf 827469) (lf 827469)) (lf 123151744958475)) (node (node (lf 12684861581) (lf 9371972909123995729972) (lf 12684861581) (lf 12684861581)) (node (lf 57729259970569) (lf 1130493675819008012) (lf 57729259970569) (lf 57729259970569)) (node (lf 25233924214) (lf 828759099599880230) (lf 25233924214) (lf 25233924214)) (lf 864776894657298456)) (node (node (lf 15637733513) (lf 1116992771199942710) (lf 15637733513) (lf 15637733513)) (node (lf 14698602707) (lf 137999715713060) (lf 14698602707) (lf 14698602707)) (lf 3162391) (lf 1035944469373550616)) (node (node (lf 12953460909) (lf 9150566950839874437184) (lf 12953460909) (lf 12953460909)) (node (lf 23623114846) (lf 1103496271069052996) (lf 23623114846) (lf 23623114846)) (lf 3342663) (lf 85769021095964)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759956) (lf 14362001480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 57731139018789) (lf 138004279394398) (lf 57731139018789) (lf 57731139018789)) (lf 3440987)) (node (node (lf 1220629) (lf 7896026217641687826484) (lf 1220629) (lf 1220629)) (node (lf 5570650179) (lf 15033253984) (lf 5570650179) (lf 5570650179)) (node (lf 1666396739890462770) (lf 7674584206371291693076) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12080021511)) (node (node (lf 8338730055520019054755) (lf 864791188845625398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436448781) (lf 134700107087892) (lf 5436448781) (lf 5436448781)) (node (lf 69826438225983) (lf 107764488126532) (lf 69826438225983) (lf 69826438225983)) (lf 98959939239960)) (node (node (lf 90067113590792198824411146) (lf 1144026463994478650) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104422856248573974) (lf 1130534359494672422) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3227941) (lf 15301640216))) (node (node (node (lf 13221601413) (lf 7084369473998944649260) (lf 13221601413) (lf 13221601413)) (node (lf 1107986675685277862) (lf 117661435084876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 108203214782563847118798918) (lf 101164197068808) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091)) (node (node (lf 117110136348821) (lf 8486367063997741006900) (lf 117110136348821) (lf 117110136348821)) (node (lf 97926681115943860034904068) (lf 1103458883646619656) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2040053) (lf 1044916484390240276) (lf 2040053) (lf 2040053)) (lf 119852807815179)) (node (node (lf 12148056197) (lf 8412634131997808754742) (lf 12148056197) (lf 12148056197)) (node (lf 6375989323) (lf 138002265882646) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 936856480001851454) (lf 3195139) (lf 3195139)) (lf 100062672109592)) (node (node (lf 3288702989) (lf 1144037459110920250) (lf 3288702989) (lf 3288702989)) (node (lf 1558297154224275482) (lf 134701986136112) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522869) (lf 6715425576528734748700))) (node (node (node (lf 106507) (lf 105564659515436) (lf 106507) (lf 106507)) (node (lf 1414164371814563866) (lf 123159530176596) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16712016103) (lf 8560226073697495678984) (lf 16712016103) (lf 16712016103)) (lf 3383707)) (node (node (lf 50031738724379) (lf 9150539922645040398388) (lf 50031738724379) (lf 50031738724379)) (node (lf 98530627489893313900199942) (lf 137997836664840) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130791) (lf 101166210138138) (lf 16712130791) (lf 16712130791)) (lf 14630469639)) (node (node (lf 15503515811) (lf 119858981978166) (lf 15503515811) (lf 15503515811)) (node (lf 1835217) (lf 138004279394330) (lf 1835217) (lf 1835217)) (lf 3195149) (lf 112155286896664)) (node (node (lf 7449485359) (lf 112163071557696) (lf 7449485359) (lf 7449485359)) (node (lf 53332690034775) (lf 138002669437008) (lf 53332690034775) (lf 53332690034775)) (lf 3506497) (lf 9371765730346996776988))) (node (node (node (lf 112161730035853) (lf 117659287601196) (lf 112161730035853) (lf 112161730035853)) (node (lf 11732696719620923899950) (lf 14362165334) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 69826438324327) (lf 828755799320117260) (lf 69826438324327) (lf 69826438324327)) (lf 85765799510027)) (node (node (lf 1581213) (lf 1144013269855191092) (lf 1581213) (lf 1581213)) (node (lf 58829979623499) (lf 1103478675124649996) (lf 58829979623499) (lf 58829979623499)) (node (lf 17249018041) (lf 909828290939273254) (lf 17249018041) (lf 17249018041)) (lf 963856087935844376)) (node (node (lf 12416491657) (lf 9372062982216054931510) (lf 12416491657) (lf 12416491657)) (node (lf 14698569875) (lf 1103509463061299236) (lf 14698569875) (lf 14698569875)) (lf 3293463) (lf 1144030862041055256)) (node (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (node (lf 17248821457) (lf 1130534361507938372) (lf 17248821457) (lf 17248821457)) (lf 3457357) (lf 8043735265026314502172))))) (node (node (node (node (node (lf 548869) (lf 9150539909450900865052) (lf 548869) (lf 548869)) (node (lf 12148170899) (lf 12885770304) (lf 12148170899) (lf 12148170899)) (node (lf 6913040483) (lf 134705744511046) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (node (lf 21475369022) (lf 125358956118106) (lf 21475369022) (lf 21475369022)) (node (lf 17047609574) (lf 101164465504268) (lf 17047609574) (lf 17047609574)) (lf 10469212167)) (node (node (lf 1335331) (lf 918834384642457654) (lf 1335331) (lf 1335331)) (node (lf 119860459299010) (lf 1130514566540247052) (lf 119860459299010) (lf 119860459299010)) (node (lf 2105595) (lf 828759099868315690) (lf 2105595) (lf 2105595)) (lf 10469212184)) (node (node (lf 15637815433) (lf 981890277923356730) (lf 15637815433) (lf 15637815433)) (node (lf 1531270608053633044) (lf 134702523793446) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195163) (lf 1144031961552699416))) (node (node (node (lf 1409392645) (lf 1144000075715657756) (lf 1409392645) (lf 1409392645)) (node (lf 30239992635415) (lf 15301640264) (lf 30239992635415) (lf 30239992635415)) (node (lf 128108474179749) (lf 7674476113383164837896) (lf 128108474179749) (lf 128108474179749)) (lf 3342687)) (node (node (lf 29139004497941) (lf 100067638165556) (lf 29139004497941) (lf 29139004497941)) (node (lf 15235326147) (lf 1117018059967381604) (lf 15235326147) (lf 15235326147)) (node (lf 2056439) (lf 792714902438805524) (lf 2056439) (lf 2056439)) (lf 954863182198259723)) (node (node (lf 10773348923200854310916) (lf 8265006136212335362102) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 16844537878) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153061709118619886) (lf 1071964475802632260) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1035926877187244056)) (node (node (lf 1409195) (lf 981902372551442490) (lf 1409195) (lf 1409195)) (node (lf 16711950549) (lf 1130511270018580522) (lf 16711950549) (lf 16711950549)) (lf 3326247) (lf 868376))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (node (lf 12953526455) (lf 125358016593996) (lf 12953526455) (lf 12953526455)) (node (lf 1071984270166999206) (lf 1044936277747367944) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375481)) (node (node (lf 954862087049461892) (lf 954862082686779444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 1103473177297993736) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523817079) (lf 1071938082557181972) (lf 8523817079) (lf 8523817079)) (lf 14227767303)) (node (node (lf 125905692565637) (lf 116560447045686) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 137999715434522) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 127550328717374) (lf 3350935) (lf 3350935)) (lf 116553870163992)) (node (node (lf 97318390243469) (lf 15435874362) (lf 97318390243469) (lf 97318390243469)) (node (lf 137453719216330) (lf 1103509463866605616) (lf 137453719216330) (lf 137453719216330)) (lf 3440955) (lf 8486313007608072929308))) (node (node (node (lf 42334217805837) (lf 11543314476) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953559197) (lf 14227947604) (lf 12953559197) (lf 12953559197)) (node (lf 7181459499) (lf 6493920523659648335884) (lf 7181459499) (lf 7181459499)) (lf 85763786211339)) (node (node (lf 15944730714125) (lf 119858847760436) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 137997836861448) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114783927) (lf 828753601907441700) (lf 17114783927) (lf 17114783927)) (lf 15435874315)) (node (node (lf 11208532105) (lf 1026920777712959542) (lf 11208532105) (lf 11208532105)) (node (lf 6107619411) (lf 1130500274499485732) (lf 6107619411) (lf 6107619411)) (lf 3211535) (lf 1026932871938015256)) (node (node (lf 7449468967) (lf 9371900858127027437632) (lf 7449468967) (lf 7449468967)) (node (lf 52232909938767) (lf 16844898366) (lf 52232909938767) (lf 52232909938767)) (lf 3195205) (lf 1116978477548388380)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 15369789635) (lf 1130517869235929162) (lf 15369789635) (lf 15369789635)) (lf 3539285)) (node (node (lf 1204243) (lf 1116987273641803820) (lf 1204243) (lf 1204243)) (node (lf 17248559289) (lf 1117012562409242714) (lf 17248559289) (lf 17248559289)) (node (lf 17047609574) (lf 936849886958714892) (lf 17047609574) (lf 17047609574)) (lf 1116987273641295883)) (node (node (lf 11208532131) (lf 1008906378532044854) (lf 11208532131) (lf 11208532131)) (node (lf 14631395522) (lf 1130534357749841932) (lf 14631395522) (lf 14631395522)) (node (lf 2105565) (lf 101166881423408) (lf 2105565) (lf 2105565)) (lf 94562832187416)) (node (node (lf 1044931881714614408) (lf 1116998268757737530) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295802005) (lf 134701315047462) (lf 14295802005) (lf 14295802005)) (lf 3326235) (lf 1117012562409111576))) (node (node (node (lf 4630814725) (lf 7527082324569524437036) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578662) (lf 136347495776328) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1099004218327990436) (lf 7674512142180183867400) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)) (node (node (lf 46732801187861) (lf 981883680853540916) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734143692867) (lf 15435907174) (lf 46734143692867) (lf 46734143692867)) (node (lf 2056419) (lf 101165002440724) (lf 2056419) (lf 2056419)) (lf 4832313355)) (node (node (lf 15369281699) (lf 105565330604086) (lf 15369281699) (lf 15369281699)) (node (lf 990906280989769868) (lf 134701985955862) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17249067233) (lf 130854232637510) (lf 17249067233) (lf 17249067233)) (lf 1144013269854748696)) (node (node (lf 26941055131685) (lf 1026940568519524410) (lf 26941055131685) (lf 26941055131685)) (node (lf 16644751572) (lf 138000118562858) (lf 16644751572) (lf 16644751572)) (lf 3178801) (lf 1144050653250650136))) (node (node (node (lf 40133852209157) (lf 1026915279751823404) (lf 40133852209157) (lf 40133852209157)) (node (lf 136902151184565) (lf 136353133035596) (lf 136902151184565) (lf 136902151184565)) (node (lf 1908841) (lf 936823494652968968) (lf 1908841) (lf 1908841)) (lf 3473785)) (node (node (lf 10256632912558071889926) (lf 918833287144243252) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 954875284410613892) (lf 1130500272620437512) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8523800679) (lf 12348538902) (lf 8523800679) (lf 8523800679)) (lf 981902372551442443)) (node (node (lf 56628540137507) (lf 963870382929657910) (lf 56628540137507) (lf 56628540137507)) (node (lf 53331750363153) (lf 16845832218) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178761) (lf 936856480001867844) (lf 3178761) (lf 3178761)) (lf 954868679756480536)) (node (node (lf 792728653582860428) (lf 139646433312826) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832853149) (lf 16845832254) (lf 14832853149) (lf 14832853149)) (lf 3244351) (lf 9371756723147742019612))) (node (node (node (lf 95118293049477) (lf 918828889097732140) (lf 95118293049477) (lf 95118293049477)) (node (lf 35738356244535) (lf 119861129461846) (lf 35738356244535) (lf 35738356244535)) (node (lf 876645) (lf 666609715362562060) (lf 876645) (lf 876645)) (lf 116553869885451)) (node (node (lf 1279038238836817932) (lf 1026919678201331764) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259986953) (lf 137998104707084) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 792723698531827748) (lf 2039929) (lf 2039929)) (lf 774704900767711256)) (node (node (lf 15637815463) (lf 126456051843126) (lf 15637815463) (lf 15637815463)) (node (lf 14698586323) (lf 1103489671851704356) (lf 14698586323) (lf 14698586323)) (lf 3326223) (lf 963886874261880856)) (node (node (lf 11215908654132681342992) (lf 9371909865326282195008) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12913288357932669026382) (lf 138004279394366) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3227975) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 119857237147676) (lf 1597587) (lf 1597587)) (node (lf 101716973740181) (lf 1117004865827602504) (lf 101716973740181) (lf 101716973740181)) (node (lf 1035953273856082082) (lf 138002668699728) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490135)) (node (node (lf 12013707411) (lf 819754092120686644) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 9372063002007264231514) (lf 4765294659) (lf 4765294659)) (node (lf 811091) (lf 6272631656766815633428) (lf 811091) (lf 811091)) (lf 963869282075574283)) (node (node (lf 11476983971) (lf 12214288438) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1103478675661520916) (lf 42336231399437) (lf 42336231399437)) (node (lf 1810621) (lf 114361557975102) (lf 1810621) (lf 1810621)) (lf 1116987273641295896)) (node (node (lf 1400875) (lf 139646433034298) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672326) (lf 137999850127398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490077) (lf 1144037459110920216))) (node (node (node (lf 13221568645) (lf 9150395803058917769260) (lf 13221568645) (lf 13221568645)) (node (lf 101167352135846) (lf 8412670172889455689804) (lf 101167352135846) (lf 101167352135846)) (node (lf 61029942616103) (lf 1044909887320145928) (lf 61029942616103) (lf 61029942616103)) (lf 3457387)) (node (node (lf 117110136283283) (lf 7822284277342989189172) (lf 117110136283283) (lf 117110136283283)) (node (lf 55531042086981) (lf 16643981418) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859763) (lf 1071957876316946452) (lf 1859763) (lf 1859763)) (lf 475147)) (node (node (lf 12148121765) (lf 12214403126) (lf 12148121765) (lf 12148121765)) (node (lf 6376005711) (lf 138001863180310) (lf 6376005711) (lf 6376005711)) (node (lf 17248821441) (lf 1071971072872398928) (lf 17248821441) (lf 17248821441)) (lf 981884780365135896)) (node (node (lf 3020251173) (lf 1117012562409111610) (lf 3020251173) (lf 3020251173)) (node (lf 52232909905947) (lf 138001058758704) (lf 52232909905947) (lf 52232909905947)) (lf 3391797) (lf 8412490002516081475612))) (node (node (node (lf 9740205138888510980100) (lf 7896071249239915102252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638576050203) (lf 119860995244116) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500738633) (lf 8560172030501967134728) (lf 66527500738633) (lf 66527500738633)) (lf 3219847)) (node (node (lf 153933305790484) (lf 8486457135990288580660) (lf 153933305790484) (lf 153933305790484)) (node (lf 1026937276964839556) (lf 1103489669972656136) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798647) (lf 130854232637462) (lf 7986798647) (lf 7986798647)) (lf 1008926169741606923)) (node (node (lf 10847144912192639614982) (lf 8412697182392592056374) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15034097868) (lf 138002265882650) (lf 15034097868) (lf 15034097868)) (lf 3293449) (lf 12885426200)) (node (node (lf 3288719403) (lf 12885491776) (lf 3288719403) (lf 3288719403)) (node (lf 14832804045) (lf 16845832262) (lf 14832804045) (lf 14832804045)) (lf 3375425) (lf 8412535038512355262492))) (node (node (node (lf 94568470126724) (lf 116559775957036) (lf 94568470126724) (lf 94568470126724)) (node (lf 69823350956079) (lf 125358687682646) (lf 69823350956079) (lf 69823350956079)) (node (lf 827437) (lf 828752500785184780) (lf 827437) (lf 827437)) (lf 125351036649483)) (node (node (lf 14832345229) (lf 126455917625396) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874249) (lf 1103473177566429196) (lf 57729796874249) (lf 57729796874249)) (node (lf 25233924200) (lf 101166210334758) (lf 25233924200) (lf 25233924200)) (lf 85766739034136)) (node (node (lf 12416589989) (lf 1144014369366818870) (lf 12416589989) (lf 12416589989)) (node (lf 14430134467) (lf 1130514568150859812) (lf 14430134467) (lf 14430134467)) (lf 3211543) (lf 116555346771992)) (node (node (lf 12886352044) (lf 9371927879724791709760) (lf 12886352044) (lf 12886352044)) (node (lf 23623114832) (lf 1130517868833275972) (lf 23623114832) (lf 23623114832)) (lf 3457353) (lf 10469572636)))) (node (node (node (node (lf 872488965) (lf 9371972895929856196636) (lf 872488965) (lf 872488965)) (node (lf 9002839869819446395028) (lf 14630469704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6778560549) (lf 138004682096734) (lf 6778560549) (lf 6778560549)) (lf 3473755)) (node (node (lf 29138736029715) (lf 8043600170231632674868) (lf 29138736029715) (lf 29138736029715)) (node (lf 6644392003) (lf 139653010145376) (lf 6644392003) (lf 6644392003)) (node (lf 2023669) (lf 828753600833699860) (lf 2023669) (lf 2023669)) (lf 12080021515)) (node (node (lf 1351717) (lf 7527136373262611120182) (lf 1351717) (lf 1351717)) (node (lf 5167947789) (lf 137998642167828) (lf 5167947789) (lf 5167947789)) (node (lf 1720444884563640414) (lf 909834889216999492) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 864790088797028376)) (node (node (lf 90068884478223274941366282) (lf 981901273039798330) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16510542034) (lf 1103478677137915946) (lf 16510542034) (lf 16510542034)) (lf 3162407) (lf 1117018059967332376))) (node (node (node (lf 11074183301) (lf 819749695013699628) (lf 11074183301) (lf 11074183301)) (node (lf 135252279746726) (lf 119860458373196) (lf 135252279746726) (lf 135252279746726)) (node (lf 108203214782563847118798886) (lf 882806691161735176) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859)) (node (node (lf 117110136283269) (lf 864790091615698996) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111747289283) (lf 137997836271624) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007269) (lf 1071938082557116436) (lf 2007269) (lf 2007269)) (lf 981896874993221643)) (node (node (lf 15369412773) (lf 918834386655871030) (lf 15369412773) (lf 15369412773)) (node (lf 7449731147) (lf 138002668584982) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 107758448312382) (lf 3227907) (lf 3227907)) (lf 12214255640)) (node (node (lf 97318390292645) (lf 1035953265466703930) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558297154224209946) (lf 138000521019440) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359031) (lf 7084360458003596869660))) (node (node (node (lf 221195) (lf 9371810775139363586092) (lf 221195) (lf 221195)) (node (lf 1414162721943142426) (lf 125358553464916) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16712016101) (lf 666609712141336588) (lf 16712016101) (lf 16712016101)) (lf 3408255)) (node (node (lf 10404224881745549475850) (lf 9371900851529957670964) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 98531217785703672605851654) (lf 1103492968507588616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130775) (lf 114361557975066) (lf 16712130775) (lf 16712130775)) (lf 15033171979)) (node (node (lf 15503646887) (lf 9371927874227233570870) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 138004682096666) (lf 1728595) (lf 1728595)) (lf 3244301) (lf 116553870278680)) (node (node (lf 3154468903) (lf 9371864829330008408128) (lf 3154468903) (lf 3154468903)) (node (lf 53332690034767) (lf 16845832286) (lf 53332690034767) (lf 53332690034767)) (lf 3522881) (lf 954848888547131420))) (node (node (node (lf 385041) (lf 9371909854331165917228) (lf 385041) (lf 385041)) (node (lf 11732696719070832541742) (lf 136353804124246) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 61030076833871) (lf 765688906628022284) (lf 61030076833871) (lf 61030076833871)) (lf 954848888546885643)) (node (node (lf 1843357) (lf 136351522422836) (lf 1843357) (lf 1843357)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016057) (lf 936849888703545382) (lf 16712016057) (lf 16712016057)) (lf 981870486713761816)) (node (node (lf 15637880997) (lf 105557948629050) (lf 15637880997) (lf 15637880997)) (node (lf 1744981) (lf 1130534359360454692) (lf 1744981) (lf 1744981)) (lf 3408153) (lf 981902372551442456)) (node (node (lf 3557187603) (lf 9371972915721065496640) (lf 3557187603) (lf 3557187603)) (node (lf 1843409) (lf 138002265882694) (lf 1843409) (lf 1843409)) (lf 3178833) (lf 8412670146501176623132))))) (node (node (node (node (node (lf 286739) (lf 9371900838335818137628) (lf 286739) (lf 286739)) (node (lf 12282388643) (lf 1116998268758081600) (lf 12282388643) (lf 12282388643)) (node (lf 7181492323) (lf 138004279394374) (lf 7181492323) (lf 7181492323)) (lf 3424597)) (node (node (lf 3288473609) (lf 9150611975841031946284) (lf 3288473609) (lf 3288473609)) (node (lf 21475369008) (lf 126458467762266) (lf 21475369008) (lf 21475369008)) (node (lf 1958118) (lf 882806691430170636) (lf 1958118) (lf 1958118)) (lf 10469212171)) (node (node (lf 2617548835) (lf 954863182198292534) (lf 2617548835) (lf 2617548835)) (node (lf 13691871426) (lf 1103496267310956556) (lf 13691871426) (lf 13691871426)) (node (lf 2056413) (lf 792726997066711082) (lf 2056413) (lf 2056413)) (lf 1116978477548142616)) (node (node (lf 15637880969) (lf 1008911876090232890) (lf 15637880969) (lf 15637880969)) (node (lf 1531270608053633044) (lf 138001058676774) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244315) (lf 1008926169741606936))) (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 1117018059967332424) (lf 34638307581975) (lf 34638307581975)) (node (lf 1099005867797004484) (lf 666607513118081032) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375457)) (node (node (lf 46731190542357) (lf 9371765743541136310324) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161633475) (lf 1144039658134257764) (lf 14161633475) (lf 14161633475)) (node (lf 2023651) (lf 7674638249566820237332) (lf 2023651) (lf 2023651)) (lf 963870381587218443)) (node (node (lf 10773348927598900822020) (lf 8412580088802280210486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912724033677) (lf 137999715434518) (lf 114912724033677) (lf 114912724033677)) (node (lf 140754603163894) (lf 114361557975110) (lf 140754603163894) (lf 140754603163894)) (lf 98963160465432)) (node (node (lf 11544125602) (lf 14362001466) (lf 11544125602) (lf 11544125602)) (node (lf 136354475983060) (lf 138000118366250) (lf 136354475983060) (lf 136354475983060)) (lf 3195179) (lf 136347495776280))) (node (node (node (lf 319495) (lf 9371765739143089799212) (lf 319495) (lf 319495)) (node (lf 136902151184567) (lf 126457528238156) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108013067185963174) (lf 1071957875511640072) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3408249)) (node (node (lf 954862087519248516) (lf 12080185396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125907840311429) (lf 1130494775062216712) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121147495) (lf 8560226080294565445652) (lf 8121147495) (lf 8121147495)) (lf 14227767307)) (node (node (lf 125906229436549) (lf 9371900852629469298742) (lf 125906229436549) (lf 125906229436549)) (node (lf 53331750412361) (lf 137999849668634) (lf 53331750412361) (lf 53331750412361)) (node (lf 3449251) (lf 114355518177342) (lf 3449251) (lf 3449251)) (lf 475160)) (node (node (lf 103915728511117) (lf 1144040757645852730) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101305051) (lf 1130531061630828592) (lf 15101305051) (lf 15101305051)) (lf 3473723) (lf 810733701947621404))) (node (node (node (lf 80999653353768227677749252) (lf 7822338316140471222316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685058221) (lf 136353669906516) (lf 12685058221) (lf 12685058221)) (node (lf 61030076801067) (lf 828743704692031500) (lf 61030076801067) (lf 61030076801067)) (lf 94560952975371)) (node (node (lf 1279038238836817932) (lf 9150566944242804670516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 1103509461182251016) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781975) (lf 828755800930730020) (lf 16577781975) (lf 16577781975)) (lf 136347495776267)) (node (node (lf 15637733541) (lf 125356540198966) (lf 15637733541) (lf 15637733541)) (node (lf 5839151171) (lf 134702523777060) (lf 5839151171) (lf 5839151171)) (lf 3244303) (lf 112157300195352)) (node (node (lf 7449600047) (lf 8486466149786613104704) (lf 7449600047) (lf 7449600047)) (node (lf 69825364451415) (lf 138002265882686) (lf 69825364451415) (lf 69825364451415)) (lf 3227973) (lf 7822284264148849655836)))) (node (node (node (node (lf 1335429) (lf 8265123215508996046876) (lf 1335429) (lf 1335429)) (node (lf 169328347856932) (lf 9372062987713613070400) (lf 169328347856932) (lf 169328347856932)) (node (lf 15369789603) (lf 138002266046538) (lf 15369789603) (lf 15369789603)) (lf 3359063)) (node (node (lf 1543675923) (lf 1144008871808679980) (lf 1543675923) (lf 1543675923)) (node (lf 17248559281) (lf 1144034160576118874) (lf 17248559281) (lf 17248559281)) (node (lf 974947) (lf 101165002047508) (lf 974947) (lf 974947)) (lf 98960878764043)) (node (node (lf 11476967587) (lf 1026920777309962294) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 137998641578004) (lf 1679437) (lf 1679437)) (node (lf 2105533) (lf 936849889374634032) (lf 2105533) (lf 2105533)) (lf 954857684640038936)) (node (node (lf 1044936279761125512) (lf 119852807815226) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 9003002017000365523092) (lf 137999849930790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375389) (lf 1144034160575987736))) (node (node (node (lf 9463472261) (lf 7822230229749414133804) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578646) (lf 16643981384) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1099005867796758692) (lf 666607517949919240) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 12080070708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412161093) (lf 136354877866086) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056403) (lf 936849887495585812) (lf 2056403) (lf 2056403)) (lf 116553870163979)) (node (node (lf 99517413499043) (lf 9150449851752004452406) (lf 99517413499043) (lf 99517413499043)) (node (lf 990904631520952460) (lf 138000520839190) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249067201) (lf 936859785516154954) (lf 17249067201) (lf 17249067201)) (lf 100059450884120)) (node (node (lf 26941055131661) (lf 1035947767908483130) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644833494) (lf 1103509463463952426) (lf 16644833494) (lf 16644833494)) (lf 3211569) (lf 6641602571436743295004))) (node (node (node (lf 40133852274697) (lf 94565114003500) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622837) (lf 139651667968076) (lf 16711622837) (lf 16711622837)) (node (lf 66527500755045) (lf 74773099429896) (lf 66527500755045) (lf 66527500755045)) (lf 3506553)) (node (node (lf 10256777027746147745798) (lf 112162266251316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1026932878448541828) (lf 134702523547656) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523800663) (lf 12348604438) (lf 8523800663) (lf 8523800663)) (lf 1008923970718318603)) (node (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (node (lf 101553310987325458780586000) (lf 16844832794) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211529) (lf 1044942872669372484) (lf 3211529) (lf 3211529)) (lf 981890277923356696)) (node (node (lf 846773498580123788) (lf 16643981370) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101305045) (lf 134703329247300) (lf 15101305045) (lf 15101305045)) (lf 3277119) (lf 7084369465202851627036))) (node (node (node (lf 112710479093893) (lf 112161729380396) (lf 112710479093893) (lf 112710479093893)) (node (lf 35738356244527) (lf 9371927891819419615318) (lf 35738356244527) (lf 35738356244527)) (node (lf 876621) (lf 7674512144379207122956) (lf 876621) (lf 876621)) (lf 117653515730955)) (node (node (lf 156132597465100) (lf 125356405981236) (lf 156132597465100) (lf 156132597465100)) (node (lf 57729796874309) (lf 137998104739852) (lf 57729796874309) (lf 57729796874309)) (node (lf 206716307161192) (lf 101166076117028) (lf 206716307161192) (lf 206716307161192)) (lf 819740897712504856)) (node (node (lf 12416508041) (lf 9371981917422762115126) (lf 12416508041) (lf 12416508041)) (node (lf 14295916739) (lf 1130511269615927332) (lf 14295916739) (lf 14295916739)) (lf 3178773) (lf 981901273039798296)) (node (node (lf 1369121227842879504) (lf 981890278997311552) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12913288357382577635406) (lf 138004682096702) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3260743) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597603) (lf 9150566931048665137180) (lf 1597603) (lf 1597603)) (node (lf 99517816152213) (lf 14227767368) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876069) (lf 1103509466014089296) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 14161191059) (lf 7084369478396991160372) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 125359358771296) (lf 5033730115) (lf 5033730115)) (node (lf 811059) (lf 6493992585651732906004) (lf 811059) (lf 811059)) (lf 981883680853491723)) (node (node (lf 12013887651) (lf 1116992771199549494) (lf 12013887651) (lf 12013887651)) (node (lf 5436448837) (lf 138001058529300) (lf 5436448837) (lf 5436448837)) (node (lf 1153058959936684220) (lf 127555697705022) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 1144008871808172056)) (node (node (lf 32438747504683) (lf 981896874993221690) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104422856248672278) (lf 1103509463195516966) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522845) (lf 1035953265466703896))) (node (node (node (lf 10000375941) (lf 9371756731943835041836) (lf 10000375941) (lf 10000375941)) (node (lf 1107986675685277862) (lf 116561923440716) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 57731273252903) (lf 909801896485797896) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 99516339626117) (lf 8043645206227906461748) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926090784102505085681668) (lf 17046683754) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1728691) (lf 81368558583828) (lf 1728691) (lf 1728691)) (lf 136347495383051)) (node (node (lf 11611185285) (lf 1116992771199664182) (lf 11611185285) (lf 11611185285)) (node (lf 7449747535) (lf 16442245142) (lf 7449747535) (lf 7449747535)) (node (lf 1157564758855778496) (lf 1071984267011932264) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 1026920777309929496)) (node (node (lf 26941055082509) (lf 1144034160575987770) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909840411) (lf 138000520953904) (lf 52232909840411) (lf 52232909840411)) (lf 3424565) (lf 774704904928591900))) (node (node (node (lf 9740205143287027277830) (lf 8412580083304722071596) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1414164371814629418) (lf 9150566961834990714964) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904835916005) (lf 936823494653034504) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)) (node (node (lf 153933305790472) (lf 954862084163272756) (lf 153933305790472) (lf 153933305790472)) (node (lf 47833655337027) (lf 1130511267736879112) (lf 47833655337027) (lf 47833655337027)) (node (lf 7986667575) (lf 1044942872669356054) (lf 7986667575) (lf 7986667575)) (lf 1026940568519524363)) (node (node (lf 10847144912193109417990) (lf 8486484158687564480566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15034097868) (lf 138002668584986) (lf 15034097868) (lf 15034097868)) (lf 3326217) (lf 1116998268757737496)) (node (node (lf 3288719399) (lf 1116998268757803072) (lf 3288719399) (lf 3288719399)) (node (lf 14832803997) (lf 138002266783818) (lf 14832803997) (lf 14832803997)) (lf 3408193) (lf 8486322014807327686684))) (node (node (node (lf 112160656171140) (lf 9150539918246993887276) (lf 112160656171140) (lf 112160656171140)) (node (lf 69823216705591) (lf 126458199326806) (lf 69823216705591) (lf 69823216705591)) (node (lf 630829) (lf 738667308863750156) (lf 630829) (lf 630829)) (lf 196619)) (node (node (lf 121506572181645) (lf 9371981916323250487348) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101532530700077023300) (lf 1103475376589717516) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712130793) (lf 882806693175001126) (lf 16712130793) (lf 16712130793)) (lf 918820090991050776)) (node (node (lf 11879620745) (lf 136351656640566) (lf 11879620745) (lf 11879620745)) (node (lf 14430134419) (lf 1103496268921569316) (lf 14430134419) (lf 14430134419)) (lf 3227927) (lf 14227767320)) (node (node (lf 3691421747) (lf 9371954901322555981888) (lf 3691421747) (lf 3691421747)) (node (lf 1843421) (lf 138001863393348) (lf 1843421) (lf 1843421)) (lf 3195211) (lf 918820093004709916)))) (node (node (node (node (lf 1409359877) (lf 1035913683316555804) (lf 1409359877) (lf 1409359877)) (node (lf 9002857884217955877012) (lf 15033172040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 128108474425541) (lf 1103512766159634536) (lf 128108474425541) (lf 128108474425541)) (lf 3539291)) (node (node (lf 29139004465171) (lf 8412535051706494795828) (lf 29139004465171) (lf 29139004465171)) (node (lf 97322144410151951708749891) (lf 126459138850916) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2056437) (lf 7674593213570546450452) (lf 2056437) (lf 2056437)) (lf 1116991671687872523)) (node (node (lf 29140078338053) (lf 7822284278442500816950) (lf 29140078338053) (lf 29140078338053)) (node (lf 12248998395249496195084) (lf 1103509461987557396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1720444884563640382) (lf 936856486981271620) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 98960878764056)) (node (node (lf 90068884532267570048622602) (lf 14227767354) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101255893) (lf 1130500274902138922) (lf 15101255893) (lf 15101255893)) (lf 3211559) (lf 1144039658134208536))) (node (node (node (lf 13221666949) (lf 7527091331768779194412) (lf 13221666949) (lf 13221666949)) (node (lf 135252212596902) (lf 9150566957436944203852) (lf 135252212596902) (lf 135252212596902)) (node (lf 108203214755541699262988326) (lf 101164197134344) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424627)) (node (node (lf 810733704834072708) (lf 105565196386356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125907840311491) (lf 137997836304392) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007253) (lf 8560172037099036901396) (lf 2007253) (lf 2007253)) (lf 1117004865827602443)) (node (node (lf 15369281669) (lf 112162400469046) (lf 15369281669) (lf 15369281669)) (node (lf 6375989319) (lf 16845094934) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 1044942872669356094) (lf 3293443) (lf 3293443)) (lf 1116992771199516696)) (node (node (lf 103915728511147) (lf 15301640250) (lf 103915728511147) (lf 103915728511147)) (node (lf 1558295504352788506) (lf 1130514568956166192) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424567) (lf 810733699665920028))) (node (node (node (lf 352267) (lf 918828887084433452) (lf 352267) (lf 352267)) (node (lf 11584834533905444192282) (lf 9371972926716181774420) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136355080093924) (lf 666609712409772044) (lf 136355080093924) (lf 136355080093924)) (lf 3441023)) (node (node (lf 10404368996933625331722) (lf 117659824472116) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98531217821735768226848774) (lf 1130514566271811592) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712130743) (lf 111055641034778) (lf 16712130743) (lf 16712130743)) (lf 1117015860944044043)) (node (node (lf 126456052375714) (lf 1008906379203444790) (lf 126456052375714) (lf 126456052375714)) (node (lf 5839167571) (lf 1103475378200330276) (lf 5839167571) (lf 5839167571)) (lf 3293453) (lf 125351037042712)) (node (node (lf 4228243499) (lf 8412670166292385923136) (lf 4228243499) (lf 4228243499)) (node (lf 69825498701915) (lf 134705745166440) (lf 69825498701915) (lf 69825498701915)) (lf 3547567) (lf 981870486714007580))) (node (node (node (lf 9961593105863934033926) (lf 119858310889516) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1581121) (lf 139652339056726) (lf 1581121) (lf 1581121)) (node (lf 61030076833839) (lf 828759097855049740) (lf 61030076833839) (lf 61030076833839)) (lf 963856087935844363)) (node (node (lf 1843393) (lf 139650057355316) (lf 1843393) (lf 1843393)) (node (lf 99740291179273090748661770) (lf 137998105034764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9445854497302812360888) (lf 101166210596902) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1026906483658555416)) (node (node (lf 15637717129) (lf 918839882200645690) (lf 15637717129) (lf 15637717129)) (node (lf 46734814781461) (lf 1130496976098770982) (lf 46734814781461) (lf 46734814781461)) (lf 3490073) (lf 1008923970718318616)) (node (node (lf 3959873587) (lf 1035933474525855808) (lf 3959873587) (lf 3959873587)) (node (lf 2105569) (lf 134704133701702) (lf 2105569) (lf 2105569)) (lf 3244369) (lf 8486457122796149047324))))))
set_option maxRecDepth 524288 in
private def p21169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c28185010352069400b81ab061a2e441db89f5170e0a2c5c180871bb139562448b9a9c9f010c7274e53803600740118aff1ca22f8a447c1050216223a728c32700ed015e02180569c9f00840284e4d891a2f220eac1df03aa2eda5bacc1d08d2303a5b9c1e717612dbe021804b0a062dd41868b7305260a841c98b6f05b5392e6f98ba102c62d826f8c50317ce0c345f2801705260e4c6f8815e9bc70e4c4d4400396fa058c5f040018086000431185a302a2001c0018de28003010c2aa857b00012576281850112ba09c44854e4980fe09ec723c5690c6e173a722c4891685390e71e8aec9c830cfc59c4de9976e089c5974de5801601fc6f2853a96cb2d946f48b9e9c7f38fc5ae41a7821e069a71fc25517612efe1868bbe8bcf190c2f345f38ba617ca71ec1c1034938ee2b2807e837b1dd414341a7837a069a71cc96d04ee2ac271bc5510ab90eee1b283db077538d602f819a9c6709c414148d7835207422e1c6570b85200630085d30ac1157e311855e8f8f071470d47758c9217622a2c5450c011c9e3ba872711ae029c3e347758eea029405588008eeb1dd405687028b5716ac0058e2d8c4614fa706cb3f0a362d0a553c3611b9915262a4860a92eb18ac1f9495f898a13c230cc6570c311926325864892b315ac03f46158c2a18bc33046058cae181247dc1f9042122f62448bee911f06a45d1484f84fe2a9c45e8400832f2d3c47d81970a1214144278b471c660a441228958909f2d3c28485010a0a37cc4af8975109e223c1388859048a0a424bac50912e9257e5a7850912be25d60e581631699257e2808e2d109d2566281850101fe2c945ac822712ea25641ef895e9bb7011c6ed81511c1a2d22719cb47169e12c42528b25047e089c553891291f7065c4e48501169e23ec1388ab69c5b223c13b8842954f1404553826d04ee2822553c50112ea09c449548fb940a07cc44548bd84e6244a0cbc1971391228e6df820e8b3b133c1f1852083e307e41074197969e065c0d581a51691065e0cb88fb1c6609c44518b4d1c5a058c0ba8abf168e2d2c02180871bb607c42ce48a3968a06b45a58b4d093e12b40c18429117a24ac4b28121114522f61228243117a04844fc48fb8a0209dc1368a0911f62d340b18b47044e2c9247dc49f096212b42808b451b0606b447d8b4b02422a9c2148183169938ce2808ab69c6319446b04e2f8b76177c32884f29c5b06040bd8b4b035a2d12451c2450496228a715c1ff04ee0962714cb4908d22d526bccd79157d389e28084889c470cfc5c74af39c462bcc57c4e258c861682711c1b7035e2d822a8c6430aa137ee022807f1bf6034229cc07f0ac607c629c85ad03e1170632d85c0980310d421c8c069607140c1848b0306463002710c1b10339387e6df84f095e706b45794e1d806201626ebc1f91b8337042784bfd972210e45fe455b8caa156a0f7cdd703dd386e01c80749c330d0c70bc341180538561fe83569c27020c0db81ee8adb00bc03a454580fe15142b64e118ace01fa707c6430bd9383608281a89c17140c6ef4e0983322712703c341177938163d187ab08f61e92701c05f035e020c6fc4e0186862eb2000c051000203322d7c55b0caa16ba6ffc6430aed37f62808a0d140a11ec5004dfb8aee190c2b34df983b637640228049167137de02e805f169137d60788dd28ae7194c2b945898c6e16225b7cb6f15860b9c5b94df3822a06a26f8c43105c137be329859c9bdb19542c24deb83a637a608781a89bcf194c2f44de58caa15926f1c0cd00a215cc329854c8ae319542b84de1805e01626efc323061115062a085a28c67195c3194ddd8b4601fc2a0856a9bb7042c0a84dd983da375e03f85ad0ca6158a6eac1ed0b5a14e42b1807f1ba230726e9c03700e9374619f8c089b9f04f46c14d6b898a35aa6d3cda70b8137361c186598c1613cc2a4c5490c9d152e2a586589b97096424c83ba9b93131c22984ee9b8f036c0744dc58c1607e42a485b90421370e26285209b3b36742e04dc1842236fe32385b58cae16d26dec64709e536de2608db68a97152c32284f29b770d7c1c14db989a60b641ca4db78402086a6dac09b042136ce24c82109b6313142794113822600626d7c607070536b631685490bb60a126d5c4d10a4117562ea85bd8cb616f22dbc6050cae18a22a3c5b7050a151c2ec4da98cb2369e32d85b29b4b07dc1084da3819608ba31fc63f093536862c986078c96181a292c50109b214922bfc5490afd367e30186178cb6185a6cec65b0c89366e2a385bf045d36661ca86030c1f196c3074d978b26365632585b69b27004c00a84149b23135c06583969b1f0f54161832a8c571924325862a884f12f42134d8d8a5613fa6c5c35f0701362600680150599361e286851507a20a440814d85842e025405f4d838982092c13082189b0314042978d7f84c6145a2bcc6370af1044e0888113097135f61e8832c9af70f4419844018a0227321fcc40107f2145a6bccadf076e2b926bbc4c1027a10ba6bac147026600626b9c3d904d6145a6b8c3d90a2d35be1e885169adb0bec1df4d6b89e235a628f8d678c8a359632d86589ac713242794d61899613ca6afc36f06e200626aecd5d08e204f447c4d5d827204f44194d5b83fe09b412b4d59822a057a6abc3db06ca0ee26aac2d905ed) (ReplayFast.packedGroup 6 0x37cc6fb80430a060c24190827b17622e940f3828184f201fa13dc1ed1c4e00046f98df70086077c03f827b04f22fec5a8851b04aa129428084af073a378c59a42798ac6194c2a6804304f109ee0008df31bee07b402181df00fe158c329854d17ee09e601182e700a907b67138341067e30720d8c5510bfd000e0018bb7000614040d88e0709122f220d8c00303622ef20eac469033e11dc17f41b1800237cc6fb8003173e077c021807f0ace190c2f6850303622f1c17681d505ba0a4c14c8bbe83ab140421884331c9906c6001800102e22ed20bac3930a3626a2001c501091200046f98df7008607540ba81b1000237cc0ea80031c3200046f981d50362000c6fb804300fe158c32985ad03da146c5d68bdd02c609ec5bc41ed800237cc6fb81d5008601fc2b486370b9e06c413c81ed1656095459241ed800237cc6fb81d5008601fc2b486370b9e06c413c85630ca616b42a680030a120a045d08e4b02c600840e581ed00a22bcc0698df516250a060008df31bee09540cb81991bf1000e0008df31bee010c5d88c1d1ba201fc2b186530b5a000c13dc1ad03d906c60008df303aa37dc021850304f606c45ae8e3f168630740498dd100fe15942b386550c8616142f680e1076e304c1868c0905260a841c982db05ce2fea0d8c043000237cc0ea827b0362118c6fb84a50a0212bc5a48e0100fe2cac5d685670126146c3218577174e0e4c1ce80d104da26a20d8cdf7032e213c11181b11c022cac5d680931bf60e4c5d341b184aa100428d81b10b4e19542b28e1700fd06c60d8819e84f737cc6fb8175969e2fbc5d18beb02ea2ccc03f80930aca19542d385f704f611a41db83010012388213dc17500fe159c32185ed1be2088c5f283931bf508a62b1807e844b382c5f341d583aa07645d141dd867e2d4a0bac33f17c9055e230830081f7140c2808ba31752146c1db8a8880cf11a44d840018002010c5928b29167e01740338e4101f62cac7138b4303ca055c08580870102390c597415788722ce2085cddd02a503ee00085011c8a000459481dd167e390459285030a0203ec59d83b708d22a3c28d8b3281f7019c592805d0086140c184830d16720c3c00a801105260a8421c8b3500460b9c16e85e90bd617b432986550c86178c29d8567056e002c03f837d012202045878aed01e20302033c105021606a45954001896212944fa800102ea089c11f8281053608a4040822700ce024c11381e300861404112825504f6055c0a88431020a041c24681a916ca2d845d88af90a361f1c07d893084f7140c2d185a10c46190c2bd85cd01a209ec1f183e7130a03fc4a94229844e0a04049805d03c6010c0338229020e05442d185a10c46190c2b5857b0b9a01fc06883eb04f5019e5ee8bc3051626140338900853727d40008175044e12c4252823f0502010c0438e270536307402e81e30a020f745d682551232120448943dd8a0606a40d2801703560c346ec833d181d0a6e02181e3044e021c713828100ba089414d851b0686392214ece4700fd0a6e6ea8e3f03560692140c1e30a022d646ed85a10c86173413d851b09122d72114c501044a09545b282290516261449880db07be1f3c07e892484532e840d38b68844b140c72a890a82eb2d3c4fa8beb00020f745e68175044a389c5f74225979a2d3c02e888f0086140c0f28343044a37a411481530b46188c2b585f100fe14fc0408be715fe0edc71e89ef08d22e8a114c43503062fb2112c1e50086021c29c4175969e017402180fb051637a404381d71c4e2fbc1a18dd9035606945d18e03035a2bfc70d8b6a800300045a7800117d627d42808175111e01740218501044a2fa4044833500fe159c32185a10536054a112c3dd04520894447809300860a740a985a30c4617c429f8be706760edc140453f8a060c345f2829307260cfc170429d8a020a6e218848d17de10e45f2428180ba010c2b5853f0b1601fc06f808701c6394c140800b0bae0a6c14e85558cae18f424d43dd911e024c02183dd02a2168c311857b01a20e4c5f243dd8a0205d60f288bc800309fc4fa80430a1212c4252850103c6089c11f895d109e0f745ac805d02ea2f0c043800101a62c74240891904aa036c5d687db03520694078810f03a512062aa81570b46188c2b5807f0902389c60e45558a0215520bac22703c6010c2808067123205d431185a302ae1556218847b091a30720bac09300ba010c2aa858b01ba038c5ee810302ea060c1fe8b791836305401082f501120152033c05d03c6010c12a80db175a06a40d28e3d020a06ac584815101020074033855f0b451aae0d5819a87bb089c4ae81e3094a12bc1ee86ab04e20f9c1ce89088d57010c28086ab1cb60f9472c807f0ace190c2d08dda9cb7140425284af073a254272cc08916ae395e1fe835a87bb2574280805d0126395413880db0fb603f43a0896307b60f746fd804f12713956049805d0a0224641f483e71bf61cbc027890293eb140c25884a50a0212bc5a3823f17122e544fa8e23076e2e441868b8f073a005c1c981a916fe095448482731351388e281850112ba09b413989b693eb14047118e54930b140c280892313ea09dc4c24e23972a2e2425884a5047e2d1c28084af0a36388c5bf825512321d2c065839d1351388e5ca8b890a36079c7118b4700ba)) (q (ReplayFast.packedGroup 6 0xa6a13cc4a5095a112c00085030a022b1c5758adb1af209e4572427b83e60a4a0cfc3b7033e089c5ca41ed84f62b4a03dc07b03d90a6e230896a84f706045e641ed8962129411f80010a062b1c55e8ad31af209ea0eacbe503aa0edc5f5407b84aa14040f68469139a146c03d41ed894a12b42258c09183a0edc0c2850304aa07b44d78b9b086e308207dcbb1095a12945d3844b053603ea032c07f0ac6194c032429b976210e45bf42979bce1532149ce23130909ee12a8227121509e628d843915110896281850115262a2c23d8a8683db140c28082550a3626da0eacbef1712140c25684a5089610e454341a18bd6066e32a85f682eb0bc41a7407d80ba01f2082c1d903c62e0a03ec093044e37ea03dcb95183a12b42528c03089610e44e14067803a01aa032c5fd06a1000e281830c800314040018081011200045778b571c1612241ee400180060224040850300fa2c0c0ba8e27020a00045f58c0f183a09540334001820a05d40018081011201f458185030a02066c4d889b70002146c03d40018a0205d4281819b136e000c0448e27183200044d283e307fa26aa000c0011be637dc0ba81050006389c03285870c8615dc5a180930086140c1c880cf009e263a0cdc0030112041412a8e5717d10416000807d020905d603e80030102022458181751cae30320bac3b70006022472b8c1480fb000c0448081000237cc28184a50a0212bc1ce8e2700fa06840ea8255136226944db81e108d2146c0cd8175167d078660e83931685075625784a5073a140c5f58b3317de2fa457f83931c1601ec53541a1895e12941ce85030a022e8c5958bad17620e4c28d8a6e80fb389c25784a5073a000c0448081010e00046f981a103aa078412a817503360edc03e8bc282eb07b40ba8b091c1630520bac50102e907b65868e0b1831066e6098c0f0a36100203ec0011be6000c04080890342078412a81d50126389c03e8df705320edc60e8469033605845bc41e197d62fa457f83b7044907560cf8aed1c162cf20d0cbad15f22eac1db8e0b1751066e0218021021216ac0d0406596862fbc049825501c1000e0328003033600020cfcb3f076e2cea0cdc16917a904166f98ba680cb00046f98df70086389c0f6806516ba2d241a081e100fd01ee2348be680cb019471380011be6140c25284af17d62e8c5f7807b16660e741c98be708d20edc535407b800237cc6fb81ed008601947138bef1746078403f8503061a09e41508be280cb07b47138003000237cc6fb8043053601fc2b285670ad2195432186370b0a169c2f6862100ca0d04082807b033e037424080070122024c0cd8b0f035605846fa8b2703662bb20cfc0011be6010c2818e3f04aa0c045d58b2b175a2ea41758393061a0a4c16d41059bee140c2808105136e03840498e0c820b38fc12a8b2b175a146c1c983ee80f7038c0008df31bee07b40218e27053601fc1a080650ace190c2f685650caa169c2c2800301b61204082827b02c2075403d81ab0336067c0848b2680f7141c281807500f6004401d830d0655075625784a5073a14040ea8b0d02ea2bb2140c51b04f909ee25784a5073a140403180e503aa2c8c0ba8b0e820b00046f98df7000607b4713829b008601fc1a08481020a01942b386430bda159432a85a70a0e140c0b0853904f60a5c140819f0356374c580815782ae0cb20cfc0011be637dc0cd819f02122df45bc846916dd14e600080031be60584284806303a214e407f81f48a7300047138df31bee07b414d801d020a12bc252839d00ca14e41758bf5071a0ea229cc0011be637dc0f680431c4e0a6c246c07f0ac6194c2a68054890312bc252839d0a022ec4595817517590d06713850307ba0c3413c82a116a10bfe1c683b0852f2cac5768b271ba6042435542818a060c2403b8b05076e2c2213dc0011be6389c14d81ed1bee00fc01b81051601055e150830c80cb00046f98df703da010c713829b00fe159432a85f704f60f740328bb117520a645d683b702ad0416021828080cb389c13d83dd04aa00046f98df703da010c14d807f0ace190c2f685650caa17dc2d38585020a0d045fb8b3f183a303c14b809308d203740cf82ff01c606ac187806500f62c221a0c0430802146c5fd8c1316860b9c14b839305b50416713827b07ba09540008df31bee07b4021829b00fe159432a85850a76041400d803f008200ec0ea84010a36304c5a18b7d0532024c084800a83ab2cfc58e8b090126039406e41059c4e09ec1ee8255000237cc6fb81ed00860a6c03f85650caa169c0ea8105034212045ba41d59c4e09ec1ee825503aa00046f98df703da010c14d807f0aca19542c28019011a03841a08401076e146c60943419c4e09ec1ee8255000237cc6fb81ed00860a6c03f85650caa16140ea8019011a03740718e510bee169c60e8c0f16120a6424641d59c4e09ec1ee80011be607b414d82930682120460e8255000237cc6fb804300fe159432a85f70b4e0754607448d88d2067c03282fe8903095428184a5095e0e74200851b1686304c1c983b71349100625784a5073a140c28089b713520edc1c98b3a87bb00046f98197832e38a45ae434184f600046f98df703da010c713829b00fe15a431b862117622d245d4830196562eb41c9851b076e0fba14dc1df16e509ee0f68e270002) (q (ReplayFast.packedGroup 6 0x2b0e0558abf9c5e084255ec1f7014a0842547c2771ad52a260d981ad19012a1e32385b503e129be63b81af19d929ae226842893eb0d841c149ef89ae368a4e6c5b90ace36ea4e1c361015626de1c189af842226ae2bd860c934b0d946b6498f8a5e10b24c2cd9b0cbd18be260862e8b33166432f448f807601e208cc48f092a0e5208bc117023212e24aec62907e5255e183830d12630f2c063490183c6384245ec4cd0a3d223e0198058909f1154514484b912611d4555423388a6113c51241d58bee3582005c1d5001508ae115849304651f6e298851681bb024c06e47cf83620d42028c0510ab91f1e6ca85d88d57359428e46618b3a196e1f985690cc1195e09a82188cab14cc28b4653898a2a9a063c3730785030e063800d01850b5603981d285970b2c00882d48c9700ec19282a10599190e25a83e88c830f7c1f9463f86be18141c0463d86da0e3a31dc143043d18e6161838e8c6f13ac1ce463587c60fca318c261027a0882117c1f704e608ba317c2610a2d0876100821c8c5b098410d462585860fa2311c5c51b2a23ea310c40f00310ef61ef83bc8c27017403085e106c2182e6d7861a8bf717ec108460181720e3a2fec40f081a00622fdc49309e517e625e85168bef1dd414245f58176087a2f6c5650bd702b407645e98b82163a12ec1f904b917960f982908bc7192427945e186c20efa2a8c03b00ed0fde184830d054235ea147c0890102021c641402f805e01da0e3c373078e0f020e2c2891bea03c401b81c7038a040c2df84bf07f10a2e1fb855081e703cc28b428985120a2c6fa80f1006e071403b85bf07aa12fc14745df87ae145a2eec26904310a3e14782890a2d174e25383e48ba3080410c45cf89c61736296842c8b9738dc034423d83e615b20cec3d50a2d0426084819d047a04922dfc0c1018e025410c45bb852a0b6a2d6c1f904ad16ae18c80688b4f0e4c06845a3898212ec129455187fe145a0e4c039039203cc03a40578aa2015a028c55100a116862c18284854b0a9415184b8847b16142d44235846a12ac11e410b808e042a0bac08902e901f60f1807c8b370f646c3406780b6019a02ac04300a90146021805080a7010c02940dd80ba03720a8c04702a101ae02d806a833b017c0ce40df80ba037a070c05d01c10b7602482dc85b7012416d42e180920b8216fc04905bd0556023815481a3011406840cf808a033a17ec06105f901a602d80688b33192c31f45978c96184a2cac64b0b7d164632b859089ff190c27f45858c86166a114c6530451160e2ef85dc8b03177c2e5457b8bbe16ea2bbc5df0b2d15ae2ef85808ad318bc31645678c5e182a2b2c62f0b29158e31c86348abf18e431845438c7217ea29fc6390be9148e32d8522853f196c14f453d8ba6189229dc5d30c0114e631b8620893f195424f45298caa1792293c6550b31126e320849a8a4718ec24d429f8bc20a7a005c543001513fe29e800a893f14ec00544858126033602280cc890312ec6c64469807a3612214c4bd08510876260821c843f130410f44618a0214a2217c5010a4510b628085268787140c1e143c58a060f121e0c503078110ae25e842e880312f421543e9897a10b21c7c4bf071d086e260821a844313041104219898208621f2c4bb09fd0f760008ae28683000456d430180022b5a14ec001157d0a6e0008ad285270004574427b84ce072a13cc2791bf603441f4857b03c209f213cc3e707ca0a7413e425587fa040a0f0c6230ba107762868515052107562e985f8833f194c2c14105801638b42d140fb80022b4203dc00100f603ec55f816f169903ee03d800101f601ec6f98509020a07540cf816f02ca072c5eb82550a062ed45ee83b7109606b45b4419f83aa0954082807b1be600040ee819f02c62b420cfc001159a14242818ac30396067a0eec0011af1075603d8df300022b240b78ba0820b01ec0b5800102d22b4207dcad302de2f3203dc0fb16aa018403d8b4f16b204145ae851b169a000455f849f095a14040bd81d503da2d145ad842916a2106c5554105969e2d345a38b4b16b207740008abf020a05ec5a281e10106378457741e1820e011c28081e083ab00040c38abe81f703ec5f38e2703a907b601a805883c3042c218848481f7389c00081e115be304c607851b01f6304c5c884ad094a14040f641e183c2389c000827b04f22b94149818717b90a4e5ca84ad094a14042218c1b086a37f44e28271156109e625884a504f109ee25884a5183a09e61db823f05250786713807b0002142425684a50a02141414881e115be2e446098c0f0a36061c0f6c443182210d455841e18a0a01ec28482911c4e000425684a503c209e45638b95030e110c0f6427983c212b4252850104f2061c122844303da306c21a82259c7227120f6c3b7044907862818b9b183a0edc122895b044e2d0a0cfc1ad1095054e0238152832f14246f581a481f7061c5eb407f8ad201fa03dc00100f62afc71381970352003c02c407b80f600040f6407b894a389c256844b096201ec5c88c1317fa078203dc4b1094a08fc713807b04f203ec0c2819f0349078611f8b3b044e25b207dc0fb1759067e0f0819f04f5078625284ad0896140c0f08b9b171e2e545cc83b70866255a0f0c4af094a0e74281829b12ae252460081e118110a6e1db8c1d1802) (ReplayFast.packedGroup 6 0xb32721ca6508e221d2720c4c50996131c4b74e3f881e04b41f44e3d8912110271cc36b1b4d38de186832e9c5f0b0c15083069c5b131455f4b0182c60f92437cb0108de11c443748cd951611c443f4891956a11c4448487190e22332714c4711089389e274815d081611642214db586ba12646da4b2b9656147a711ccb104e62caa6dacdb5071d388622d83e495cb116c5724e1b814a084a70cc2a10615385e55184551455375655184751115361e6c382128f33191c2da8dd50f3211d4388c843157a1c423ccc965157a1e6242cc47510b13836139859c9c1702944764e07881e04b42144c1189e604746084e0389ce12e2700c0cb199d24ee237893a9bfb07a41434df981560e0a6fbc1f70aaa36f26f8c0ab183921f6423887d01961c5a6f5c0a70e59128624e84a1088137a64d783889bc70f8c28e4ddd85b2114c279864d0abe10ea5fbc1f709aa148a310c40708f62fda163c42b08520b1c3104ddb89d208ea4d5c35f135636926e8c46d1ba11bd605586f49bab1edc23a88189147228c6b04dd188ea1eda3dac46d08e21ed26e6c06301dd370e4d78552949718342b580d4948709241f242a983ee083a153c2a7055121c6237847110e1220e238846f105921a6434888308ea11cc4364883910611dc52148cd911a11dc525486988de11b42388868906320c423b88cc9b6702b460e4a3588de11b451a4c7b83d2072a60ec49118f523b61398c1c870f36cc1c348cb919623b423988cc919711bc23688ca917b11ec45e45a18b42198a6dfc1390395228e0fb88a29b5f17a45d54da78a02138c25c4d9f91f608440fb890e97df098c5f7491389ea191c2da88fb042207dc4894d9b982213ca6c6c0b30031361e6df84f49b0b1154463462b87e618ac277460187aa0b1430045e38b8a13142f14d7f84c619526bdca2b08da28925f5cbeb1569075613681d4978714ac5e14d7984e607526b6c013035133b600a8011018923c623688f099a711b45554cb584d601cc5eb4aa7898a2a9a3edc4bb0fb506f60de84f2954f02ac5534cb189a209cc28f4c838a5e10ba5a8c407098e2d422d6c27112be36742d64c8191f636fc4af4c7b89e631de32385b50c0a2dca4d5c9ab0705310e08e8c21914613d260ec5471b492f8e22e8be28a8b115c2a24bd783e62f5a60dc4db088128a623d8a28983311ec54c4c1588f62982384c0ad01561c22609c47b11e930462248646981f0ddc25c438186c217846cf8380981b0ddc31b4c09815a02ac3794c0381160192600c2870eea13c24efc46d13bd2ff60538aa697f7127428b4be986be2fa232cc6590711195625d865484bb09746d381f097ef0b6421d4bf5880e11ec2354bf184e2269a330c3e304e219825f7c1f303a52fb622c842897d711b45544be9899237325f3c04106612d565aa8d6097cb32a465a851b19612f8e09c842a97bb04e42144bd78272074a3cec79d08da1e9a5e4cbbd14092f1e2368a74978713642164bbf976e208a5dec46d13f52ede236881a976b11b452e4bb191ea11ec47f4b739b660e0a544c8ef08da23e2002c089000929be5448a6e9203011c4804a21868a28825a7c02716e5213e1768b4e889f113c42745ab810a16aa59fc3d9167d2eb61398daa8c63092c31840678102019a140c52f0501149629585249757017402f825c8a9315246b14ba988b612025d3c4b5088d2e965598aa308e62922559c46f08da2912513c4d30992133c5594a2185d62dfa119ca27046628825d1c10703c605425cfc36d07850a9625c82a50573104c00c4115822a068a016c02d05de106c15c4b1d84ce2c72086c10d02bd2e6e2ae858502492e661ea838e972b0d841c0454b8a9614725c8c4bd136d2e3e25484b7047d2e261c980ce970706e40924b7f96fe0bc41798d5296ff353417a8d4e96fb109c5bcc4b3071d2dd61d883af07aa0dac1c74b4f85d22d3a5b9c1b700d51516205842686a715141a94b6f820e05425b5c1991ab52da66148b65995a0bac6574b6197fe0bc45f84b5d89962d6670f8da496af38bc47d4b558c8e16d46d24b538c0a0e225a8c4ef0a4619125a7c2e518a52d2e205842896930304592c4c1164911262da8212888b11242538444968f0b9c68f405180a201a25a2c5491b15124e24c8493072918e61b583d50c712d0e262851c967f01cc1984b3d84e2370a17ec29905f92b1e56384f496772b8c61f4b398a8e23ea240c4d909012b8e17582f11a35091e26f824715c52cd605583888d57310c66980d31961189e3558626966712242244b2f84e636ac595c2831653160c3314b278b6a0842592c2691ae12c8e1e68516963b050c321c64304312c4e20584468aa702ac6dd40058aa617bc17582db000a014a587c5d505090a06272842e83cf079c1404b0d808a2562154c2a909712c262fb84f4960b11bc49f4b03933211bc4e44b01949211dc4454aff88de291a3fec46f146d1f0e23787f88e47130c2e646ff8e461f0c37f80ab0ff91f0e05280ad0ee11c8e39187c3014e234a4dbc5351afd12462488493136d2be6272898e95e709445714aef840a02d410f4aed84d601cc0e74aeb84e60a12574cc3919ee0b9c67c4ae589b62b8e29983e495bf04d41104adb88f6335256bc0a71b752b4e130821895a306dc63d4acd8196334a24dc49b0ace0e02564c3d906592b1e32385b511f5)))) (q (q (ReplayFast.packedGroup 6 0x1cbc3a0477b922e25ea387c92504ee261a385c7090ef51bb6376870b0f6602ac3d7470b814a029c41746ed8e1e1bb4056870a85a700ec25e84bf05420b4a1a8c80106a11f361fe83b08e631c043ff80ab0f891cbe39787308e131c246f587cc8c170d8430583b8921b09c4139890c920709cc4814947928e268c13689e493db26a44a8826d13d93c5e17582e318a93c56007801705a13c4e1b58e029e2304f45f64d9d9ac236746ad4f0f823a2fb25d6c3d31d5d2bae5758bac992f06cc0d78c969e1b034c65447c783f21f1a5bfc44d05da2dfa5d3c4ab174d3c2e1c682d09e1305a459945e584c61792783c017002a082a5bcc3d505862de43124f05881e04c43124e7184e239c4750409f83fa027c1084b7195ce3c0c60b47338296062238cc2eb16e11bbe38c8733015a1bba781c2eb18093c0604480871781387e2658e1f05510a5e14b82da9dff041c77ec1d702a53aee573817d159d0b4e19282d28f970c9c2a8478f81123aea2fbc4cb0bed1db622a8a5c8e43201405587ca8df71c8437d80ad0ed91df63be878f0f293bee274823e98f709442f2428384da356c141819518f5177e25f826b0bbd3be604d8ac69487137c5214d9989c610b2619c043008a012461942ff89fa0bfa001c003054201ea6c5cd8b06be366277bc27703fe095a5f8c0970785280e1eb838e8ba3090c2e8498b89ce220c77080189253280c4c5827712512e6e2168482965312641cc4aeb96522baa067c9eb17e229fa013c027036e2e6c5a740938126033a77ace87017d08a60f18228803b00740294ef388da28aa12cc1ff04b13bc641988fb10a13bbe67c82271a253bb6205845708512fb62058bec9dd7011402382309dd337840c44ee7878e0f0a593c0ab164d3b961e480c68a9315246c54c11982210aa2e9c04102910866127813d1dca086428785d308513b9625a84289dc7029c1c44ee18822111a2ccc5990a4136de1308ee0848309046db4ee1848217426ecc08b066a376276fc0410a8d2d165a28db081eb10e421a8d2a81e703d4079448d8086123216dc33905320b6a76ec3c9173d2736297897584ca12fc2ef4465939a23ea0dac9751ac5042623281b5083204224c2c4cf130a167276dc1f91c593b660a7843c9daf13b41d74ed5815a3692769c1f7157d3b460fc8258872b0d7c1ca4ecf879a1952766c2e71aa13b2e2e182569b9325d46e44ec9815a0e22763c4b5094e08ea762c1f90a453b0e61c8439187d3b0603b81d29d7f2de41f44ba3822e06a2082c107020a2e8a5ebc26317ad001619980049ca309a47284b4f81062d3a75ec3c7018d09e602282789d770bc40118052935f154c0fc89ae9d7300fc6c480c09d6f09ac3ed465784ce195a75ac2670a2d3ace01f82cc9b7b13246de4eb19b8e365c47d45f78bee13c2757c52d0a02145a756c1f9157f029455f4eab86c2029c6d0c3831b42371a3e3c7c71d413aa655a846f14993a9e1ef8daa9d4b0b0c2134d21881a0b042134d07885610a420682cc9a0b12d4674c4a704711cbe138872e84130b241044a27881e04c421440c5807e03124bdc97b141d22a651388a8945b051c51642a586d60a92673c2c106de0e3a607c4e7181d2b466828ad119cd31f66888d210a363492537ca6f1a0e31f40db8ce8907309cc13888389d4709c412c48a784da229a686c4a9088d33be6868c85036e33ba2d5c041084d155601485aa8a8f0a8400c430b8616103415083e88007000c03d420f8a8e083a1dac5c30aaa0ed412c4a2d84d228b2117c4d1045d25ee4e9826d12f53a8613882849d3f0dec6bac3cd078528b66ba8e971d3d2856516846f142924be27482070971245e48b892e9d3f02c410d490384e2240a74ec2e905ea30fa74dc429096a1034207821f1d3302c400c4e978406081400c420984d20b0474b4207840e082400c4d69898a35a22a5c4c50a953a5e05d8e92925f263413b892e9d2b0d241fa4e9395de087c10180189d2302ec110437789d60ddc10484b89d1f0d941f38db8959301cc564490984e209cc484474b84da1d2a3bec77d0f0e0f9c3bf478f8f1e3a361ed8784923f260413b891e922f09cc13889169d1728c41a48a4e9d13165432f47db87a61f6a743c095012e12e253cc1f903ee2432454c4c714f1225e44b827711513a1627384429d0724ac3a980cb13d13a0626284c914fd39fe26284cb12f139f62288aae9cf739042774e798a6a18ba73bce6b043139d613982829ce7059c11d4e719652147a737c5a1196139b627384b90573104415c48838826220a30ac2bd071d0e5e26780cb175a18541cb42a589ce0a92735c12b02760062734c3750822380a4fcc47113f12a9644384711549222e23a846d1115223623a846d111937de2658df69833306454e4e6783ee02ac1084e658cb61482572c25115c937566ea847108da2212313c62707e5398e1ef83e314d939865d68da90551226e26784d111351df61ef83e30ef9397e1598b949cbb0a143e3c7c70421396e2da857c9cb3026c1c449af815626ba72ac1f71385394e0558de89ad335a42794e51816e051c10f4e4d87ca13741d4407980f2392e01d80f89b230d941ed8d909c9311745794dc38156370a723c2af1b1524f605589f49107056c223483f907e11dc2378842907f24f4238883e9063220c418407980f203e2722c00f002e) (ReplayFast.packedGroup 6 0x4dc00c42799e4609ac13383a3073e1bcc37c82790f920cf440b8707100a1c843f2433d9b623c743ee42798df21bcc1d18267073e3c8c1c8826b04f20cf438d8db10e550cf619e83b91162194c45643b99d5636c4473433d91b636c445542798bc602943e386491c1609d428e89a10d5e267426284f31c5a06f432386450c9e12640fe85910c3235942bf80ef01aa020c13c8dfb16860cf41dc451d84ea382c05287c7183a124435b8993136a27d4301860d1aca15ac2bd80d901aa027c02782791bf6147419e860a8c93029432485fb050a26d42eb860513e9178e37e8707015a1bc42f180db0edd1bf637e87791db61d1237ecc1d0f1a1d244fa81f901b6180c2e08ea28df30e7c1d18f2304d6099c28786f90dfa1cb40568c1d1b321eb44e98eab15291cb62e78f2913463ac452c4649814a17ec4d08eb114ad17ee14285d70bb216d432485fa8dfb236437e8d9911651bf66cc88e91d561cb237cc26b04ce1f2413383a304d60e7c79186fd100e1f744028743122e1be23a1c72316ad1bf61f88743102e1bf43ef89270f822d5a3a1c7431e3a1f923a1c7210e3a1c1a390cdc513e91c7660e80ab0e091bce1cf83a31e4609ac13382630e3a1c843f387ef0f7a37c43794721873e143c3a187211b6636644f247439b32230a390c3a30a1e3664507471d84c6099c13587210e8622dc45a88c10e3a194e05386528e871c843a189f313c6263475587568e871c8426287e90e9e1d343a1898186c202b46d047e9814a2d5c60e89808e431fa43f387ef0f7a2a9c37947078e0e1c8405380a511b51c1e3bc8707015a1caa44ac27304e22252453c8a711653ca6052870a90bb21743d44f27856620ba768c4ed0761178e2f18ed09e4b11b44e44f238a2a031a790c3a302053c7e2dc857f0ad2036417a83f49e3b3074378cf1d0fba02ac3784f1d815a02943a24cd399a62ada78dc96708da25c278cc79b08da1e9278bc16d1be60732789cdf303191ffe1cf810282a3075c08385b102a11ece3d987fe9da309c47684f0b895612c425b8ba29ddb09dc2ce4ee184ee36aa21ec4cd087905460f181509bc7133c6f14ecb85d23c5a763c4bf1e2531ee1318c7a9a1b12cc68642fd86720bf203ec33300f91106273844081ef099c07b461587aa185200ec08100393ad62738ee08e8313b43a04e9b81e2308a10cc45d0431111e28084a5095a111c24142a5897e0a9273ec2691d35396e13188d6915313246ee4741898a22a2089c741032100f601e81129073075c41c42cf80760a8419282ce96772cec6934e59817202cc15c4db19d421dd46d84e2584da36fa706c2c31a42109c259840f1406380e3008d8c8b2b1654116465b87c6196c706497b819625ea6f5c0cb1b95058e26d8b4b02c62c4a6e5c27703fe26126dfc1ff13dd36f60ae84869b530f447574d9388161892684c2ab1cb12c0626d840b08ae3bb4580844697d3029c5f44401825a1002676cd630eea3a82639c26303e636fa638c457048d0cbe557847b15690c0e1e58303057e0cba2d8ce250b62384a42cc46d10b110f6203847b087931be1c68c6298db00fc7854c6b8816380a591c5031645062e0a581e903152d160658b448bd31174123425981b609b46e385e904b117562ea822c81af011402180d698d3160c7504a87950e36c2633c4631d95110e7638442882b029405587e6817f249420a8d93001e02fa632c65d0b8618646e54c63807e33b416848d580c606bc56847738026005c72282c705a11cc622d8a428e4b1cc43b980a7015a1c923b9c773014a2352630c4e108592766136827713b1317e2fe814307d1317613381431d25308e01b8076968b029406a8e5b1b492c9e2378a4e92432424490462787be189a119c233164e11542298a9e964f39f455444018bfa10022fbc26d0bed27f61548da9196127061338e97043d26261628b98930f1434198497b89ea03542bf864e888310442204927924e1314549463b84ce18ea494c267026a17420abc1570661249e3918a80924b005400880be922f245c05380ab0f91245e40180a511b11f0605380ab0f81217641380a511f9214e6688caf01a63102424c3db14fd211e5408e63152508e625484b7047120ee0cc82d91a1120be0568dc507111d2e1338205016218ea397c4c11d6917d613485f48be3066477b45ef85562d120a0c1f7164e36f207bc141017a087a04ac51515a6088404a803701ee01dc1ea80c08a8304e45f6444f864a3862113c72f0e9609cc13b8742820b023c11381048483098412042338466113c51743078076151a16fc43105bd015601182f100a90546113815085bb0c3418383cb0785055629d834e804331b40108c5c80fb0b8c2dd40219cae31bc199802118c605546118c5f18e231a4044839300f9008616e8c2318be31c4634805d18ce05c40b4816318e63194630808703b200842a0848d067e31b22d3c3cf071d15061768c6c85bb05540b78c6682ab31b462e8c63105e31cc21b81ed18d60b9414a8c71067e0b742f885410bde15e40aa822718d105560aa80070b4d01560448054907310dc0a9482f830e319a400c929138e09b44b747ff92d227f413689c08f671ecc493827713111ece1398271121d1ebe494827304e224423acc7591076212413b885c8eb320e4423826d10a51d2e397874b0eb11d0608681928e5f)) (q (ReplayFast.packedGroup 6 0x8ee11d83770a5a34341e0437786ee3b5a56fc26b0bf120f627683ac8a97182c47c44e985862b7c217caff15590f06272842e86ef0ddc11d84e50cb908ee2a583c10476113441e84e917c920f6121813d043a0e3409e8c748a970f0411d854b058620f456fc4531acd20f62a583c11a1a2ab4697823a8a972d5c1e0823b107a114c5158a1b146211ec56f854b143e0f9c1e78a1d07662fc45a5483d96ae3a046438d0d078208ec2268aad1822208457f803d87ae113441e842b016600f25abcc87078208ec6ad8453098e28ac5ab82c31a39359e68e8a2a96af0f041b5823b089a30443fa8a0301362d5c4c84d5b9a1a0f0411d8aad1a5e321c6868ab1098a0f041b5823b089a30444108a0301362d5c4e24c11814a3042643cd0d190d34be1618afe990f1e8c2298760878308ec22683c1048604f46828428878308ec1e08c8717cb23d422988c68bdf11c441943c18bde343424183c1041a0ddc5348a65182a294c56f8a5b1ad22f944f08271133d2f9612281010186245c5f245ef9be20f066868377078229842298a1687831eac2f7845314360f045154d1d88de284a1e0c23b089a11c41e088648bdf29dc11d844d18320f0609c85ef08550de61bc83c09a1b08ec643c44d09d313a40ae8b128ba304f42e84377847634341bb8d1d08a628ac4638929190d347647a89291831343611d8d0d04760ddc226842b0556347422984c70ec213cc3238605166a285a68eca611be21e8a686c13919db390c6f88c978f4a11c43894c8788e221921bbc4bd089a102c0ae8e271d6a111c1bb8c86991704fc0968018990f11345f68e07027e006263ac44d08553196206840f125d3076253823e98332ab4238888898072c9c55b4a6b881629aa5bec92f18b92d2e5a5803d889a348425e8427096612b4253803c969711342158429059217f215fc2bf084d0b1e21582bf058d2d0e272842c967b0d7c762488188e2220208bc11703952ce61e385168cbb0dac1ce40bf817e3bd231fc63f0cb924be05e892e93f302d415c403d807a0e3a42cc85913f12a1e2368a6488870f9c59e423b847611546bd42a588da29ea11dc4ed046608ec1528237073e23bc52e879b0156110c55584c50fcf23a44df44438e462d5c4df423b88862a1c53a879b09d213243f3881b02ba09144df8ead047623ba543c4e9054a17344fd8a75155633b44df492f816a00623f3c4ed04661f9c15284e90b991f9e152810102ba29d415283d3089a358c32287e7150a34341e147e79aca2aac1f387e6854b2a5c59c82a4846f13a4100824302ba08da152c2a5088713b411942a582ba23bc5a1844d054a091457c8aab137e13140fc879b11d238b42218a8714ba026c53a811d06d61d6c50142a582ba2d0c276844d13f61e6c76b8eb516962aac2808df114ba12fc1b58ba50c0224bc72c82a4969736c44df444389d20f8c2a58479088527e64fc885696872d0c5db8818968726fc54b8b3911de07e4512879b014a3c7c1084b399252375211dc20104752b7e1f1854a94330dd473649d984ee3a9c1ef80db18c92616065898492fb160c51f493983e63ba45f7491b84961f72481c3d10e5d1bf637e891b0dfa27644be46fd8dfa09b4481893890c338946ad886103322862217cb9b085d2a9e1b58e6c954b02644c48018952b0e9408141a1876e068218ac315152a0c4c1888c86952b347418c8c8a862b323469783151a3d273628089cc951b0aa408e8a3e94b3121c2924a5784da2c3c6df470983f21c22152c3af16ea0dac75a82c5040e02641524a3f9bfa0b524dac26b1369288602c818e8eb707b40c746f58dea1c7e05680a70e3d0ad615a875a83a301c40e84a0f814a2ce24f9c86513cb11c451549e384ca140476749d3823a2fba4d1c24b03e604d44d149b580e607424d1c7dd1c3a064a4d0c0c7075926566d683f4932702dc74c42b7852a0ada4c6c14303a523a60558b5691bb237410f45f5817617d425b8a028c7b134413b8e6487670f2431e430587660c12473cbad0761237625b838e91b704d42fa48c183ee370a45bc52b0bbd0b5613582d4916b02ec1348a03116712dc10d48b1807e392a08cc597023122ae4558c5b1d9a354a455ca211d963162446c1bd010e036241ec2c307aa2df2415c3d90661205e70b8ab4900f201c646808b18fd201e04180851a1d20160d68c748ffb09e40e9437b9abe0e3a1bcc37b06f200623e1c7c310451fbe22e8a428b5b16b44ea47e990ba273c50588fd0f8e2ae23f3c9bf13f62cf455545ad945e28c446385ad13211f967868c3a8fbb099c56f47c198322a6a08ac115046d067625f819c8f6335846b38cb08f5b2184386883d10562d143d847799a6e03d46804775922e1c140568728866f0cdc601432f992e008216dc32f1571068617e81a105b51dbe25b836f06e239ac2fa474f80e638da3a6c88d15491d1613588268e8713942e6472d951a11bc51f45d58baa0a12395c0a51d611c6e46c8eab0e51055e28a81568e1709b4142470984da39722d7cb4f0b5e384a37ec903132909e6131827904d6040a20ac4150e99192613886488df31ff453246f788160fa2379c6f708de1c0a378c40307d1194e3f688bf014a1d52324c2850eea257a30cc02f0399182e23788ce8bc71c243858807014a237228ec46f13310ee608e8b4a867b04e45d241378252) (q (ReplayFast.packedGroup 6 0x12d407b48dd82720f3c46e89bd85820b241c68c5c91bb099c5778c5f017a23723d0cd21144e10ac1648b7c8f0326f427683b908be2ca41298d7b1e3611b40a088f916aa1e043d082d91a551e8640f80a50f411e0640580a50f012ca678d84ed075e099c25f83cf137a11b47578a051af2334a4decb7f13f50dc671289bc841312dc1b84133841204ca516c53318f50afe20682be8c2b0dbc30a4a2183ae16c2082c04702090cde0ed833682c7115c0b1491389963b4a46ac1e911a91dce00787728f6f0bd478140b7945a02da1dcc3b91e3611642a08c108773074448987b70772357a489ca8911f2182c22c8c74877311641dc88a2900328fc08e8800813b00ac2de81f71dd602723dbc7b710791c9e37f846d0e4d1e660a0879909e91ede4898dd508b23042388c7110f6d244e0a0854109ea191c2da8a21122611b46cf8f19014a2eda489c1d112263c640528bbe944307442a08a889227050448988f89257029478c462d9a4634ac1718d32893f23e45aa81bd12550fe601f85be83a318b409a81d1093e092c48d81f307f200de01b80311e2e0622421c1f31236092c05e83f8893f074431685411086127c5104ab389ce12d42254a21826a27e40c182d51252099c5ab49f9826a099c3ee86570406148c2df807111ad148e0d489b4893f127c273865c87f304d413d8df307f1127e421862d09da099c260849f1b520eba24fc62d04ce04d449488430a8213b40a0849f042a087c04d8f191792148c78d449f84ce195c258819d07fe14da10ac4b7042a127a1fcc13500b206221d5cda907550b7616e832a83a30fe4316813504ce130442189f90fba195c78581d1136a00442df49f984ce130427689f91b520ec24fccb290ec7122422241d184ce130478581d11d2d111e15982b10ec50fe63168267026a15046bd84c10282210c22387dd0cae02f42588f0b1d2e288413d82bd02d60fe41ad88aa888f2ca41ea8267026a15042768d7b15de13040a089f911ba02f410a82b915660dac2238e6c95672acc1d74b29826a37cc0b4827a9567016414983f987f222aa4fcc135057a0b141c689c0888f111c74249ef9bc2074a421c8430c5b3c446ea4523961209cc4bd8a7e89c309a4748449f8c2a0dc2204c92f1cd608821b8c203125e262474b423181962ca44f741e389c214040f1824b0982360c31684b9027627e20f1c24b04c212dc1b8836f1ced054e55189fb14ba2acc477409d813a16f406589ef0462041c0f181530b3e127c20483670a45357e6ea8ba500e6132c27988a30ca204742c18bef147e2f222fac1f310dd051e23789da826702ec2fa8a03028e04ca6aec46d0f35356e5518a9f15561ec623d87b097632ec447c422f819608ba683c52f17c9321e1258261098204d40f986571e16072a5f2c19d17492ed6270898e96af3c645e48bbf1e36132c50880a716a72ed45324a1189e606f432381e90b2237340e949dd947a11bc545499b8a8221ba4c9ca3b08de29ea4a5c1f71229210e2a08ba4900307c4154890e8253003c0948ec08f5f1ebc4004841898e252a32cc9dd04da266a095c0b7027604ac32c40b784d2177411080b71d2d196613489931d2e086a274c4e9108211b442144e988e211d44b2414189da11340a084e904662d4c50884cb190e289c5ee8d77096a1034155863b013624bc32c8a1696a70504276823309d208ec226845312da2d5c5138bdd1aee12d420682ab0c76358404d892f0c8e2d4c5304b359cfa10a425a8e5092971324265894a89d305042268b3517ca35ec683813909d210aa683cbe513e500f6161803c97cb05042298455153e2cd42268b57027210ac161842e966b05042268c87166a35ec5f28a17027210ac1558d5b0fea341c0f481f313aa284426581bc9a0f09ac6834d5b942207dc6974b35990e0504226845508a62a7c47a813908560aac59a4d2f815a37a259ac23b12da132c53084f30c8e181459a87a29a0f0b540e9806d1a0d321e4f98b5788a6050460c4a11847624d20a0cc870a8205046bd41338266357a42fca1110be11bc4314a1188e211dc5084141990e1504643814116ae115411d89671a5e27ec3cd839f14ea358432285bd1c4a26fa5bfcb7f12cd34be11d89670e4611343cd89a311de3b4c080881a9a3b23e441988bf15fe22ba686caa312ce22144df8aff13f51c8e3918e7e990f21bc22681411baa31d62058ea496af2d5c2a0844d16ae0504608c40b1d4a21ba5f8c2c1040624ba5abc4550476259c54b8dd516ae27ec5bfc1d5137d2d5e22a823b12ce132c226814116ae2aac4d188ef0a5e14043cd8ed30bbe206a5abc4550476259c6b08645137e359413b8ea71dba2a12553c4bf154d2d2e6f0818c909f2dfc4278c5105de315a40bce9d18820bb469341418282150440b4ac3897a36a240bc817023a050411d8d5d14d7228c7148970902f29ac0a047e7972a23920a0c23b09da35ec22a881714ba259c0a089fb1ac2191c32885c30b06375455988ef04ce04d456141419af6115411d896714ba1f9c53a844d1baa268c47781410f352bfe0cc8d9c8fcf35ec22a823b089a375413c8a5d12ce1f9c09a89a31ac2191c32885c30b0627ec4b38ac3850626fa3f3c967099623bc3f3879a956735846d988a30ca2206c08e8583147e2aca1bbc4cb06ed17c64b388850be226fa1bbc1f71585) (ReplayFast.packedGroup 6 0x71e0a084cb09de191c2da8147117e194c6d241478282054c0a381c704f6050423885f710a109ee09e8269099613bc32885830c8e170c276828306d235e44e841c7828e071c13d8376887f29a43d88a60877311c47218c971cce20ca1bbc141099613bc328858308e21d64142427b838e050426584ef0c8e16d413d8e43192e399c68e427b838e054c04e827b10dd071e2768253028e050426584ef0ca2160c3228d650c8e16d40a9809d0272150413c870103d2071c1bb8a8d1cea2c9a1bbcbb1196223fa0e3c4ed04f204e426584ef0ca2160c32385c3050612f45d683b104f614720a3c14102a602740a38367026604f413484cb09de191c30284ed166a0dc44f081c70306190c6848220838f1d2c0998269131a01b462f82ab0c962e540e389f086e304cc1d84369826609a425e88e6828f051c1b3c47110b509ee1b584bd0c72180416180b31c7e17f41058da6828f051c4f0875506ee22fa0a3c153029a0b0c0a341539baa2ef4236815303a2356c13d837d013a13b4154c5cf0761054e236827b06fa054a13dc2a91baa132c0a084ef0ca2160c5de81d109da117c09a8267050e07a413d81d31ab22d2a1aec8290f622082154c2a910b2050426584ef0ca2160c236870b08e22132154c141099613bc32885830c8e16d41ae89df08da234c1548da5023a1bfc51f8a3486bb02743ff8bbd0282132c27786510b06191c2da846d174a2004477434b9ab20622118c71f0dea1efa04ec09d1079079e0538a1081eb101c23f8ed8813b027449a809d04620d2c27681e701ea094c78d8e29080e0f5c276826b129e0b64454847b17aa25e438885f8869702744b84231813a0ee44b6414d8272047e1eb83e91d7e38fc20680b91b1903d60f381331e35027607a89d50772079c04e80f5023e21040a084ef029a264432285bd0c8e170c57f88610e190536420814109de191c2da886311f211d44518da51446047404d8b7910bd047e0998d7a81eb02740f383d7077221040a084ef0c8a0dc407a846106ba127c274840709de19342af82d9087e05340238ddd08fa191430785bd0a7e22fc3aa86b910b62fdc11888a3023e1f141b4836709fe0aac16189011aaa0d2c4ed44e9977a03d224fc47110a911860998bbc86e313b424f825306e21184203809d077221040a084ef0c9a157c27482d9087e052c7778cce89d321040a084ef0c8e170c43d8b6b134d127e1b8809d03ce04cc2368d0c88c30dc404e81e70772210423086e5028213bc3228a7711ea1fdc3d14461826611b44404371813a079c1dc84ed06e2094c2748c1886e33754099c13d0265027604e89d5013a079c1dc8841028213bc13586510b06191c2e18d7b02720a0c4c8435d8dca118445d409d82820ee40f3809d01ea0dc445f81f7093e2d441ae89eb06ca35d44f8449f877221040a084ef03ce027407a8371117e191437284618ea21fdc4f34371826a04cc5de40f59082050427786450c1e16f427687531d0627a44ff82d904620e641cd84951bba11e428d8a090e22118204ec4ed03ce09ac1eb84bf013a0ebc6bc8eaf0f55027604e84ed02820ee442084ef0c8a16f430781e7093e0dc4129840707ae21040a084ef0c9a157c27687030e660b64454843f01ea117c09c8f050a451cce20388df08da1f141618a748e07050427786450b7a264c712851c813b0ee43d1870307721b940a0884109de19142de860f03ce127c1b8809d11e91c4629683ae813b191c2da8645055202746d24703877229da1b8c135026611b41b88a7505b226fc3cd826d04610dc63cb837114e51c060e581d31ab23ba224fc1e7077221040a084ef0ca2160c32385b509da127c12988f90552047451f842f09d329ec16c8ccf01961e9224fc0bb11b604d43ee8133042a2e920f3c3b91082050427781e70fd61c043ec8647093e16d432288a512da101c274883f07aa0b0c6da8ec51229127e276825310820504277864f0afe19342af86470b6a23e44b5873b129a24cc0528abf05b2084c24f80d9092e10fc08e81e900961cca380c4ed075e0ee4420814109de191c2da81e70fd61c0c38084710f591c061e787390e02079c3f583b91082050427786470b6a1c0c0a084ef08de1c4460c84070e522df43e2471189de191430786470b6a2af438882c311ea237c16c80cb12f6026c1cc835d17311c4632385b5157a233a381c8f90e221e644518b55023a026c5bc84770ecd1c0627683af079e1ed41dc8841028213bc32287eb0e061c0420387f305861f243e2c6470b6a19146da8bf68e031b943e288090e021fde451809d16a91fce0f3886e8f6b0ee4420814109de191438181e70f691c0e27687f30e060eba3f5c1e70e7204f43ebc86f0f0318946328b788e07183c2de87eb0e06207c40580cb05b20e64118849504e622a441284790a5a118239ccdd503cf13b41d788dd0f020ee4420814109de193c2bf86450c1e1fdc4068739080e24d449688a50fb2253c39e86a905b237745848ead157e0294249847d03ce11fc06a888d03c22c3239cc8a10e721f5c7568910901b0f3c0a084ef0c8a16f432385b5165207dc5ab8b51101a2af42378db516fb0b0c3b4480d901a1fb43828e250fc52d5e3d1891310412ca645f85f7115d1fde47c89710f4a244c41147678ece244c3fb48dd8f0213b446e83ae81ef099c5778c5f07d2))))) (q (q (q (ReplayFast.packedGroup 6 0xcc201bc24b006e05846db820109d611840bc4205890612aa0bcc16104c2174411b845f02c2090413085d106aa08146bd41618496058401b83a106aa08640bc416182c20ec2102c63b07b905861258161040a085c09e83550de9085e569818f0406057a102c42508bd05861aa8161040a3c441658642840b0d54125845902f30b2c0d24161842e092c01b826108263b1c102820308120044318816102f2262a318c26104960d54110838d0dee0692255c5f71a6d085e1d8824b006e085c318870104c2088409d821b1d2e12ac38581670e0a1102385c261043612ac5598705931e122210bc24b0e0a080c10b818902be1c14125821703260d5422c8d7b071a0af2382c0b5017a092c01b8dcf154e1c0622f81128897139c15c844a8c770e3475c41538c76054c17382f11a8118ee69d8c4905d634e221bc437186918be6078a1900310b4600a82d0849b223c31d4037806e040401b87010a66093413083a907ae02ec10d84b10c5d1c0601b8101075d00de125803689d30ff41ee443799b20bc466b415398960b8c6264037806e0984274815283c710dc3c94153806e054c1e781e30e022b4a325c64b18711c0e0698cce83c700dc0f18153079e09841c6821b0e0312c473c41e382a600dc1e783a50e0204f43818261006e054c1e784350e02085c0f187630a6a09840b082908e0708cc1498e788e03054c130853502f20a420d2c2bd1af5054e1d784ed006e09fc0d281528deb11fc6bd45f78bee28aa21bc3490ed110d6459838e886710cc21a84371a5910ce67c84331a05194e29982908c9733e41758cfc8c870f746bd463b9c3a0882316c03f05a100de01b83ac8b8308646ea40378b8200da300c331061116fe2df82208be30e2472143dd909e22aa180c3dd06020b8c1a044e9911e016405e822088ff205c27442bd967611fc5a38c4084130e3415e8208884b0984318813d084a190a28ec2c306a9127e0838a211df906961d281a5108627ca0d2c49f034913a66228d3305d634aa23ec4e90a39069610c8bc710862b9412681a51dba11f430085f10e0a1eac3c9874713b21e2a24fc261049a14cc24f4413896a1044209892f043517c630080cb1996333c16c85f08c0324544b6883b108917c670488888b830eb423e85c10ec21fd449a8a1b142e2b5c05380cb149517062fc85c104322f1a2e0c47d049a18b42e087d901962b94414848315b620822e0c47d0c0218b456b86030b8218242af8ae5043218ec22689a308da17c4555463b88da2aac54f84cf0c4118b610c8d5c8c03294c5348777049a25140658ae50906305466a45f989b2263a2fbca29146114765388a9d07ce211a274ce631092211a23fcae305c630f2212c42517e22b4a0a9ca05156a00de126853302a61e9454d80371c9a120412383a1156e25c453d83e3159900de01b847d049a14cc1d08a7b0f4a098423f8970806f093401b447f81962cc423f44d7902e18b224fc50108ff2f9423f819d10dd11fe4de8b1c82872c740a183f987f2088201bc2191baa09840f9891b026a00dc2df415387460e9423e89710f4a299453d8a2b02a60d7c26b80cb0706180c307839905b22b94556447d849a36dc10084df08c339cc123443f89b6093c71040758a060f342fc403996f20b0c1ea8ce71c6e00e41bd8f0500e910565d189b4821f0b545768b3f1592043c6b68ede8773036c13e437786ee3afa1bfcb7905863c141bbc14506f50d76201837f1bed04be09789c085ff0b0c1d942098412086a141c46d127509ee09883e8816f22d416080b683cf302420a41d596f218940e8c0b9016617f20a3cb3f0a8e2b2204ec147013a25c207bc54102721c0204ec1471c5203dc13d8147013a09e4141813503aa24b4237873d0fb21c8c49f87811422029c4a240f781ee051c71440f7828e09ec04e82790506074409a81d5125a03dc3ec873d12da251426381e681ef04d413c8aef0f4203dc16482c11d2e39dc17f89c08507051c14185411e350a0e0a0827b013a09e40a384f50c8e16d4141892d114a1cf43ec896d014a131c5084283823a04e423687d5113e386c39b427b813a09ec14181d1028e05042e78e7b0c8a3594496891512da25e413888bc8507051c13d84ed06e23c6a13dc1471c52051c13d88a50e7a37c44a2427b84f60e7c04e427b89da0ec40a0814709ea193c2b481d5029a0b0c49a893f1d2a25820eac1471e35071e0ec8dd882a71e940538822828f054c0a381d51391054e5028147813a051c13d8153099611c47218c9710de1ee45fe89311199054e0a981c7027a1f5c13dc141099613bc0a981c7027a027413c82830c8e09ec30281d108de35e4768835d07d212d431d809b1d7a0ddc4fa8a93158628f21bbc43f15861be21aec09d038e07440a084cb09de191c302827b028e0a0c7688d790556173c1ae843f1dc61eaa1aec1d10b9e0d72141c27b013a132c0a38ed10fda1d544f08bfd1d7a27c213dc153038e027413c813d01ee0b24160838d1d25071e0a38153013a071c0a084cb09de191c2da83b90282132c27786470b6a11c4237827b1065071e0e38141099613bc32385b5028e054c04e813904f20a0c26583691b4a28443e443698eea245c3bb42838282054c0a381c7013a04e413c84cb09de191c2da846f04f61f243058a11013618e213dcda5013618e43fc80a50ed1) (ReplayFast.packedGroup 6 0x185455241058056041212cc4e31905085617d88f884130ac46bd41299e0e0a9a08fc265164502664cd806d8252085403682590a02047c16482c1040e139425e838d071612e404c85fc80db01b410a81cb09da14dc12c886f04d6177c03a820884b313b41d8806d80da08541e985010a5a2b7c437406d80da072c0a0839f0e8213c432686450abe359430782690e82098410e825908de29ec5458443140909a6036821504cf0db46ba406d828201b404b874109e2191c302854b0df2264c2a987691c8e1d82130ca3b149e29245098621148d01b60948215012e21bc135826107d2103c20688d700da303400c426184d60f4c6c480c501f201b416682a30c6d09664d389c513223a3c4d94215885e131c04b854b04b211bc10a42598f862c0c7568768849f0d9476241d18966074450141cb8bea072a121c07b0bbd072e094824304ca21bc0e581d3048a37846f98188848704a443782630396074c6f9802f048a062210fcb9b050103de13581f301ed04a60948b0512e104a60948141097a21bc04e821f07ae36046398195099613c432385c316063bdc601421f843e132c04b814109e2191c302854b16b2025c2a586f904860aac1ae83e8843f3b7443781291d3e027410f83e9079a391472d830700da0de2121c6f9172a277210fc40f0bfa01b472d421d88de2ada10dc7e711b10866056849118ee13ba10bc8751daa1ee2094c09d025221ba10ac82313923ab43d2412998e607cc131812903510826185807a8407118437e82d90f5d08066898d1505d630ea0a1c535041104d63c682fb0ed5002e14c800b05f904ae04d803985fe00e2058c9f51c85025e09580b1012d04ce1ec874e812f025c09582150a822faa058c24f087e14ac0588201025f05746ed412b825604bc49485c0825f02c452c812b812e04ac1348203028604cc10c812b07b2130428084e3042a04d41d382d5082a003c00b812f13f2060c1b98e7d0c5a1d3a0a1c12b04d2025c0a18203816224a42e8874c828704cc0958269043213041d54133812e0864095813301761dbc4c482690c2a086c749412b825602c44948214827b0b64667412b827a08541338219042e04ac32b82030fba04d449481430b7e00c422f8424842f00dc49482588287099c3c08142842b025c448413d843209844988097042e00dc09e8267043204d41218097042a087c04d821c84c300dc1218259812e096209ec09704c204f43a6426184c2025c3a6426184c208643c082a884c3116410c412b8fba195c1338135074209840954219974a025c10c8ea882570804101845f0255078e0f1875684b3273c3d48a0b12ee295c53e421d904e273c505897704b22a420f1c74904da1cfa04bc037012e24a404e40c183c61d8204bcdd5027a0dc41218201012e33a41f4409786e2090c6828dd5027a0dc4121821d10de1e0401f82010bba030404b82ab01361744284823b098212e426184ef0c8e18142f844ab9ba638da22cc7810759112e1978c94888311dc3fc4409833e03821fcc9bf08ea21421b8c03701390ad6255890d0e1d02c615a80b1049e00dc04e8a0b157225dc13982db1cdd0ad67888037013a02c41278bea849b11d4449424b8302186211bc09d17d5088627383ac843704d43a641538eba0ad43af40b58a8e35f2058c0b1043202d2058c0370162099c204413b827609dc139897e82772414138891c817b14541ad8330816b02c41338dd4816302c410c80b50cae375205ac153016a02c425887da816302c42418037017904ae1268424816304ec05a80b102a6092c095821a82770dc4110813d0276054c1258ba702ca08da1b8c0b102a6092c09580b4849714c421f413b88b6116409d822102fe08de01b809d0ef605e43ce413b816a116c058812b81760eb2058c0b50162092c09540b1816a0dc410d80b10bba04ec7888153074600dc0bf8237013a1dec14d4371896e139c1ce4153816a04ac00b80b507f20e9c0a982bf1ba9054e05a83f9002e0e9c0a985c106e110465348c1514c90e9e09a852282a712240a98441075e10442704153806e02d424483f9013a116c3bd8f111af614dc0a982a100f62c920a9c8b508b6004400a835b074e054c0b9844a86e30dc422f43f9896a00dc04e8ea885170fe41458d3905de35021fccd4507f23522270c45b183512d610c8ba4895726ec4fb826d12c5118623089ec88ff134428f85950cbd118649082771212260a1a5c02f069510d64a3891f04e209cc483442582be063a209c0b70e25102604e889087f30b8c69f428b85d20b9469d40b58812130405a865709620a2a05ac5c1016908262818b38816b02d401b8dd5027a0fe437b8483017b02743bd82db1a3102d605a8657096210241e783ff0e5d02d620483cf016a088421a813d04122e9205ac38d017a02d46ea813d0bfa0fa2204c0370205098625a8bf107d1092e2448440848329342398aa8842f209c5338a91139e3aac3d440b788ea1e6a01bc24b006e09841264037806e040405b80370496098409a81f309c2085a05bcdd5043200dc1258dd5016e0ec211bc4c108be286409542178ca60ec20bcc7e5199900de07f8036812b12dc1ce4037849603ec01b40038a0e140c03d80030c0100de01b8219049600dc6ea8d7f026a02545f7416188be11fa01bc3b1006e092c130820916ea321c1ad83d51bea)) (q (ReplayFast.packedGroup 6 0x2e1c61c864b0112034c64e8e9b1bea0a241878d8119e60cdc0ec8d031c22122c70782de806700240788c9d006630e40698cc880673784004402d85ea0512004c00919ee00cc6648cdb19fe31e41a28cf90c960e4c0168cfb0542255c50d4033801207b467b402d86260682014c08506a201a2004c00905c633e2004cc79001230e418c8085024e1f3c02a400998f20164019803119ca327415b8d0108360c64014840f0b0a179c01680090575103e2ae85550807039466d42b7863200a4042818519e62d3c2ae85611c1e179c29d8cf906660adc03e834f06fa0e441f883a8824f0cd467f4009801202ac09343d3861e0ac2194cb21163e145a16ec4bd1ae10b462418d36858f07e427a8c210896194215fc139013108c615f8c8b058d088626d8220828f08c43ae87f1014a2312067c017000612f404b854102720b445ee842b0b2a100c15582dd065209e406181470fde103c52c814506d2033c65b8cbb05da07b461540cf8f5e033c21a84d305b2362c1e98cc50592146c47f440f94b2120a0a3c595028d0ca625e801702720b442158a270a2e0ca446b42dd84c607cc20742d185a212cc206841f089e0f441fe82dc889f11742278279075d113e22e8017033a0ec2005c04900c2002a207c5170652074a168c1390c4a117400b84bd076235bc0a3c2790759005e25685030a1204e45ee83e900f6113c0e98185030603ea00ac09d140e25cc13689ca800703f41ec84590006110c00a830d05a20ec200ac017002a00440a34003996a01cc25e840f0a6e35cc1ad8002881f116422e82bf081e3a7c186440f88ba103a22cc35b1591112e08e897c885f02942178abc86f3025c47c434b871a0312197c32f08950d06276823b070e094a0e5c97706f2259a07bc54118e62f5c0f9813901ee0d2a0cac265097a14042978d70831704740c54145832a05140a08a2e832b05145178097118e26440fc8c43028a06544ea8d7b06821fd4517809913e613d44be8650837306e41434195832a28c46bd84bd028a025c463850106821fd4517852f04ca35c40e5811d08b2065457c8a30832b35ec0ca89d5006e231c0a28a2f12be191c2da84b9023a123225cc19513aa00dc4638145145e131404c89911902026c5bc8a1711d21d820cac145145e257c32385b51af6025c4638195091b07c44c8419584fe0514517895f0ca2160c28c83410fea047404c89910b5a38cc0ca81ad136a21921a0c341028a28bc24682b1142611cc23b8a2502722192246cef3144a038c0a28a2f0282123401c809b158e2642246c145145e050410c8a1688b3387c49a43c1873e286a0a2c1450ec10dfe26d84b8828b0d040a28990863b13441168e891b5505161bf81f90976287c24689d50a66051450b80ab1bd2270c47d8a1d0b72047c2b289e50fea219422c80ef063a284a0a2c1f9078228c40a283a1126a286c13b8984891b0f0451881f904e23974055848d142d0f061e08990860716d430283028783025c46381f909b214ac6bd87ef08ba24d4579876113aa295c1368a1b1cba0e840558a16828b0f0451881451af50f061e0837f143e12344ea85e91ba90f061bf8a1f078235ec29a8a310fde14cc26b45358a0222da26bc9d5091b19841d08a1a87831fd40528eb11dba28721bfc3a314360dfc1d28a1686ff025c46389af0ec10d0604b88c6858318142da82c08607084424c8df8828b14ac3f74131828a04c400c40cd811e0332168c07306060db41bf8f051c050a6e280829b04060d02133c00d05a1077e0eb8534817308d40ae83af1baa02e429583c081730ebc26f85c107ca143c2df815d0b8202e41aa81590ba2099c63784d7090606a42fb8c471a1634b469a8d191a4a008c044805f03be0ccc24642678752099c2db45c18a8e02e40b9816d02ce040c2e0826b1d36074a2e0c3a91dba16de2db847d0d5502e61d784df02b217041f280b90ba116fe0b5816513dd02e61d485bf017202cc0a3c35b028d16fe03985be8ba3151c08145c18a8e05b40b382d5020516fe287850d01f116de1aa80c10efa34c22a3c54709c11656161842a8a8f17a407f83ae80db2de4036453594422dba291ccf9067e33fa270c0ff09c20eba283ccaf19560b8c65644e1945a375225cc45707c90dd61ba839c896b14dc2ef440f944e00640a282c684f7103c13d44598a060f2c6bf44478c8216dc4fa4137826e0732221c4bb0885111609c8c731be624e2221c5010a5635ca21fc4df0a620f9210fc52f043d074620f81d086cf0d9c502432d8a8e0cb2217cd9701dd0cbe010832f036e328211cc2390c6d10764928614882b0f5c05c88b11405100631f8de287a70d7c269849a8757105c5e4406f87b201bc5f343a7813a0e1e04b8379828213d4323846d054e0bec1ec888b00e6099407c809b00e623e44e9844886bb12945fd430b8296111217dc41717490a9e04e8141012e11b415382fb06160d741ea84bf1b020dc620b8cd286bb23e420b8bbf1b662992185c2ff08ea3744164884509962afc389430790ea08643dc42ff88ea20ca153c46d012e23e44af86470b6a0a9a17dc417012e232c23982b1023a228c49f42c983f2252a160c0ad042610741c342b181322e92154c7650ee20abc3af4153888e054a153c7a510460a8e55e89708413105c10440f589aa03d2140c00f080109a625f8e3884c3) (q (ReplayFast.packedGroup 6 0x143c28485df03da005408183f702ae0e9428785090562145439782790e8a28544e7872d01b600bc0638069014a085446840c7986e33841758cde805f036c0748eb10b1e234447088f90c2e269200ac50f0a12177c13181030a2a0564063801518461544017813507fa069200ac50f0a12177c1318159018e040c28a872f019e10746f0830d03621f2c08d838d013a35ec3a28b690402078c00a80a511e106c628a8e5706550566131850f0a12177c54a40c78a1e14242ef82630206063c0ac82b11846154401785a7171e05c40638a1482b3098c28785090bbe040c08dc50f0a12177c1e7872f083a0ff476e8157061a01c40e1832b040e0e341c5826102b2307408d41a1883a12aa0cdc09711d5020e147808b010630920c7c09704a505d61248097074202e2009c0130501055601188fc828f05ec125413584f60dda098c0a501d1049e4c28499072d049611d84f4821f07c447d80fd823a026c5f6806c81e304e4067809881d7086452d40e581a6336206fc48105a1033621b80d3198e0bc465f40c789d2040a062c4fd195d02362968c6101fa0f1c0468097173e030a051c715106a02ac43b408d8e8602345e180ff046d02361e383c5011a38bc1d9408d890e14941e389a0810f079c3de40818c4a026203ec42b084e10346454077828e1c9416c86fa80d304d43d340658b5610a2031c4cd1655015e436847b10d50156219877880a712f46354051812e229201ec0a7014a2262011c8f90c1601243e488af00462394019871a8073000c15f40239512008c01c8098804722bc01188a503fe02740a088f9007a23fc4af82770c8e319c6b5403d91f20f2c54484bd1b0217ba011c03d11fe008c5a1403d807a23ac0a084f50c9e15a41e58635018e237a01ec8f9115e05042f783cb1512140c25e89b7117e1d0c32488fe807304e441840338a962a24024803901360b0c0a087c907aa107427a86470b2203bc0318edd1c6d008e187869b0d3a1464286852d0a5e23ac45f8023007a088c11d84f50c8e193c32885910ad2160c01987c907e62c241fa828703b20cd4045895900fe38ec0f085390ab609f402883db173e2392028c3ef1b8e036c39480a301d606ec03540338066008e011804991f22a2400185ee804714b446c852f117e23ac187869b0d3a1f2402488df09922fa46b1835f0a9206d40de86470c8a193c32883e10c0a183c2b4858307060fd4142808b03b201fc032809d0af20b8c111802280931464286852f0a5a23ac06388bf0f921a6c34e88e5013a088c11d84f51612191c32786510b2218142b4858304360fd41f9828705560d1419a808b03b20cc44ac806303c20ee4075403d8a5e0272019c52b11fa00cc6c2803d11dd00ce29588fd0a5a23ac29788bf09ea193c2b483f5068a19442c1828703d223e408785ee804b0bfc4774023819a0e6200ec3d904d601cc07c40099d86311a003c0db1c55001600e800719f633e4002857503360bf467f83b719b5001667c8cc9000a32740478008803b332400e8cfd061e385200ec30f000e33ec189831118f233dc2a880e319b6001464e808f000e33ec00e85751bda037c1db8cfe803b001464e808f19f20026004801c800f008c63c800706463852003ccfd19f233240198009000e33dc0128c390f1e15342b9801c8067001464e808f199100960118de118f1008e0028c9d19b6039472b8024800f001464e800718f2008c2018024800f00ec1928077091e0a845c382cd0bbe001c67e83fb06ad001e192848f007601dc15082cd059e105c1be8005193a07b461c801f01c633e40d5800905d60224029854f0ae2149c057808d000e04c40928ce4805302040284025805230e467e8005193a0094004864b006500a60f68028807f0d240a2402999fa33dc0028c9d004a33e4199831905c600a2019c31b007d008e1908358803b2e2467f4005800a387461c83f119f2015467e864b066602240118cf7071a0074187834f006617fa00ec02319ee0224024800507e200242a88eb318f20a8400e8cfb0aae0c4c0aa405587fa0012011c049000a0fc400480230f1e06c40ba404981fa001201fc01d0102172a019cc390012015a011c30f0632308c63c400580aa00240028cf71c3a30e41d48391004633f43c7854d1bce01f467c4023807e01541d48391000a33dc70e8c39004633e4019854d1bce148c2dd403380122e1c019403f9c3a2ba4002c055075207b4002800906aa030467e4005872201a467c805500122e1c61c800519fa0c9c1908c7919f601241768d01076200fc27c8b49018900160048cf9072200142bc800919b6024c6644069810e015413383b1170a2e1c26e8e1d00d1021e02a83a880d33a1c20f8423031d01561ad8cfd00aa0d6c67e838d19ee01a41be80091c3a30e4011878f0a9e14a477982ba80d30bc470e8c3880ab0e3418b8cf680930a5c00e4033803a014c63c8087038a33ca004c0091cae33f2004c0090066012402a8c39005e15b41e8859b03e6040a02ac049006600245c380551992040c06981dd05123272024c04900ab00246f08cf9199233fc1c9803300120d145c38c390c96034c1ff8c9d1d3637d448183c1018501260198cf900920024081827f19b633fc67a805d00aa15b411e81ab038e33ca02accf90066332467f839319b6017467a8103066601240048345170a) (ReplayFast.packedGroup 6 0xe1c0df84ed0a5e10b427184f50c8a183c54b81cb0f362a146c88a748403040404b8af9070e2ed427682330396206c04b802309ea191c2da8abd0f3507be1c384ed0046072c40d89130f3504a604b850102520c32046c08d075d078e0a082b1023a387c14189648393025c0e141c789da210427786470c8a16d40e382ab0386390c0aa8c1903c6047437881c883c711c410b8e28839327240dd8a7a838f13bc3238605038b13b47218155038a3b242388822838b13b472181551d921ee20e1c4ed14d605520dfc1bf09da02341d841bf89da023477283ae8377134c59e41b384de05820d8cc311856146c617405b88e2272200bc3d1002e2e42023c05b008d041602d8104835f016c6f241a580b60d4a03fc05b00fd063e02d84fe8217016c085416180b607ba099c5190265055e7248788829b2f0c5494133812e23940a2813314aa0acc3c58e5303f226ca099c417074a05d41d08a6d0f16256c549809711ca2d1440a852b0a02177c4664131902a04ae6d98a54822f21fc23a8a84822311b454540f789e2191c2da8111042604ac07b411189e2191c2da81f10fbe36cc4ce40f7828213c432385b503e226c4237899681db02ac18140bb817606cc0db8b9c81772d7c0d78b62815b2b4446a81b319d5017629985e4803b026c00e405b80ba016c27a814100b5029e04b815480bb1ad404b86470b862eac011805b8dd2016c02e4061815623b202fc0ab14b5017635c80610d6a09c402e805f04b6170c2eb8ea080c32f0c375405b80c21ba401b83a500b61a4c33681010cfa029409886ae80b700dc1d1805b014e040433c40a7874600dc02d80a702021992053c3a3006e016c0558131020219ea02dc05b0b26365430380a7015a2dca053c72915ae1a5202dc05d00b617ac0768075814e1ca2030c0bb00ea1ba404b805d022e04cc030866d074219bc0a2836507b60eec30d85971b7203da030c1330d3a018402e814d077e12546ab83bd00b6055c1d486d3139a2be4088867e82af018402f83a10d96096435784791756171c2b1846b0d85053630d861f0b2e16045d58ae50dca053435883a10d5d05361b283db1b721ab2099c05d00c2017c2f083810c261874155856302661ca4053867904ca053434883d90caa23e4280846d0d421a645fa85450dc90536030805d07020abc347413380c201742f0861f0b02186c303893d175619aa08bc6970ce2045c36683a10d8202ac35981318c462eaa08bc6710d2e14cc02e805f022e1b0435d86b3175609742e285c70b9204746ca85430aca23ec098809b0d0204cc5bc86d908da1b5a099c3d700c2016c35e8349063e0aac4ba84af071d045e4d786b2817701d436f86d501761b3c1b2805d00c2025c1df88eb0c3e16045d589b8817700dc1d088eb14b619cc055861280eb01d405d86e8822310bc35340f795ca1b9205dc53309761bac36e86b501761aa404b80f70d8e0e842a340f780ba016c34e8bab023e17242f686868177017402f81ff04ee097c2e285811b2a198c2ce86d1006e0e8434e86c71cce19da03ac05d00b6025c05d869f0d6e2eac2e4856500ea1a242f580ed0d92026c1d980f7097e0f246c0868c81ef11d4371847705861afa03ac0750dc611b4373407584ca14bc03a40bb812e1a7405d89e3022203dc57c86a281ef02ec4f180f70222136402e8bab0b92159423a81310cea19a4638821e822303dc26c805b085e11d4724867481ef136423a8e490d0502ee25d852f023e1a1c281805d01760f246bf86670d1636bc09840bb80ba016c07b80ed0176164a07bc0ad0d8d02ee3038d951b4a084424c838315f21a92059c4bf076100660a3836b0742006450181ed01660f5c13c801901f201cc0a380bb01ee0f5c13c801901f201cc5d240bb81760f5c13c801901f20dac501828d0a820b3c12140bb87ae09e400c80f900e60dac5018edd1c3206fc05d828d048502ee0df83d704f2006407c8073028e03dc1eb801906d609e407c8073140607b41cf83a103620d540b081568167063c07d81ba8033070c099827906d6105405d80b300320ae40f9811080330e7c1c681a506aa09e41b584151c3a02cc1d0814d003217f43214019871a00646bd839f071a06941aa8e1d074205341ee4019826602ec05983a106d609e420a8147097e09ec2138019041639a40a64111828e09e41b584bf09ce3b1c1058111022d070e1c68e1d0176026c1d081b1028e063c04e877b1a2230ec0e182e71a25070e4eb8a33126e23b44644133871a140c252807b06120dd4099414d829a117a0dfc147013a0e840c781b10ef62f340ddc3a1073e12d40d8c3a1028e140413c81b1013a14bc0ce82b10272051c0d8809d0a0209e468341b1826a1ffc2978d98834b0d6c59f41599c3a0e3a0abc23308be08120a3c4eb0cb904d65f58ea900062242023c047045100f6377803d0fa202ac3dd411b88ea2a7a017c47314b9005628785090bbe098c081801506da3b9a00ac50f0a12177c00a813904c6040c1fe81c902ae2e9200acedd0a1e14242ef826302060054017811b02ae0ac41d28a15026a06fc08183a502b2061470e814702d60a2c2d382350ef612a42e6415987ba060c15e413582060e9415881cd035209ec120411b8a1e14242ef826304a900be28785090bbe098c08183fd005d031e228814480d33c4c0e6402f84c6)))) (q (q (ReplayFast.packedGroup 6 0x2652033c023012e2a044f888e5102a1b6c4d98067152236cc52a80bb023a0ac407b8117150a06ac1538125028e193c3288a6d0ad2160c0a281b507ea0a1414383e1069a06ca07bc1411df22de205dc1f903e2083c2bd826d0ca204944ad4067812e23944d9802313e220540a68271141e1e2a011c8cd022203f401180bb152201b4549806704760412011c0bb1522008c00b82b1023a01b454984c500ce08ec07b4105935a20444958c8080472a0401183f101762a44036847d00ce02ec548823b00da2a4c262862a81fb02ec0ca8a90804702ec54880970046019c0a380bb02622a4205dc0670a66028c05d87ef028a26cc40a8a551e4e2a12069c0ed0c5102ee03380bb0a661fbc0ba40bb80ce0e8c2a340b3814a02ac3fd406780ce02cc54882a7150902ce0338a910146256c40a814101d604aa051c09711c9019e04b88e500ce0e8c536878b014623044ad40a380ce0e9452a406780ce0e8426e80970f1623940518e491509028e0a2895b14aa07dc1598e5280cf29b40338a93026613640ab8a93026613640518e4912a9028e549813309b205140658ae504a2392409e8a8280cf025c0518067113a1ca40658dcb1159019e05180670f1602943e98deb0fbd019e03387351b4a16cc6b28eed0e8d019e1f184cf028a02cc3e980cb1b4a16cc307839b05b2019a059cb450c6a18a42da88fb1215028e04b88eb101e254c3c381f7157a16cc2de80fd1371019e5728812806b034c25e84bb006a117c0c3817302fe10c40334035806a034c02584bd097637842508233180a2f7c0bd81c10165022e04580d880cf034c0338de116ce2ecc002849f15f9022e076857c806b022c0b880d300ce144c25d84bf098205ec70e80591bc2003c01a818703a6041405181a301750416033851303a6144425e850b09760ca45888b151632008420d81b7110d022e0b880d300ce1444289850b097e1304045817b020a063470e8de1030e074c5858bc516f60ca40db81ac831b12fc04580d3009612f4260823b0682297c3cf88f312d202ac06c856b1c61041623c81711ad2034c0bd81451c3a01646f0801b006a061c0b781bf0b460e1c1008453031a04145b681c105de2dda082c067040a2ee45968b1517020ab4082420583b208145c58af5055e16ba102c1071dfa167c2938b828403019c5858bc516f62e5c0a88b40837f1274251823e835b1c5c43c80ab106d063625e84bf0ed905c60698067176612f425d817102fe117c5b381730862001424f8de115f905c6069817103da2f3a0b8cbdf028a0b945e940d3828a084c0b881c100ce12f425d84bf01a62b8456281bf15aa08040c68ac108be041c2188efd093e169455d85f305a62b6456e8333053206b2100c0d303822b8456c82e91d7506fe0e080d315c20b8c56c40d38382034c0df8bf305ce2ffa0dfc1c101a62ffc1768c17037e05f45ec41bf897a12ec0e08c1708be10c45ff81711726084c25f8b771dfe127c2d28b070be60b4c6058299067206b61d6839105c1034e0b882eb171a0bac06987b702fa2f4a069c21302e2070403384bd0976063422f821508620bac0338f011dfe37bc2a68e4f16c212f425f84c118c62c6c0698b3682e3070410281ad040205c40df42158e322dda0dfc1bf028908160d68204842707040338bc115962eec105c2eb028906b60d681c1028a0bb417a8bfe835b0704570814505d22b6205dc06701762bec57881ad15ed08165738171159d070625d84bf0f99069e176814482d30bcc0a240ff85ce0512059c1450a2212f425f8c1715ce0b8c5fc82cb04ce1dcc01a832c80cf019c07f80b280cf019c0b485a280cf019c2858c6102d22f2c25d809d0ef502ce25d80b282d3019c251812182ba3bea033c067097612f422f406780ce04840d384bb090605a20d3c4bb097a08ca0b4c2db183d048624e850b0859019e25f808b097a13040a08483183e08140d38b7b041608441d3822317be11cc23688f9024205a41228181172e2b9c0f28b6f0b3e156c0338b0b038207d2108caa308f62aaa105c4bd153e11b45564205897e022c0a08483183e10440a08baf08c6130447c8df10f4908065b88144837f2f641758bd281fb133c13b8da281d7387c07e8b5c8117068409286510b06193c2b480eb037e01b40e389e114b605045328a610d8a11c42638285180207640a28dc907ea0cd40458160838f071c04b82010e3a008a100c141012e086401141cb824a191c2da802303e20fe20a4c0970e4d03ae276809702aa05140df806d0342071409286510b06193c2b48141038e05240758db313c20a1414383f503b20d341a386c514ca11c40b041498282208c2388541060d01be0378148839321d423a8a5c80b7016c42841c7812e02c401c81c5812e13b40aa8f191be22d4a0dfc5cf1079033e29680ce834301b404e4195812e008a094c4d91c922e92056cad1015a201463f40e581ca316a036c1cb0a5e03c457c806c816313b4676815480db01b42e7886f03960d6c0df84bd016204a46c78ed080db072c4378195037e2be4036811d039101b604b806d0282025c0e38f0f039101b66c983d500da0b0c0d040b1812e06fc2728141098613bc3238605094e072c0e188cd038a047404d808101610716323860509ca129c0e58097038621bc08e819516f20fa415581c483972be410080970282) (q (ReplayFast.packedGroup 6 0xe416180030256109a001c127024a11a401c82c307420dac210817f04d205f407d80530006120c04d81670242002201cc3a1007204e4093c1270c4a04ae253865c824f0e84015412587420052064cd1f188203fc693409d841a032200bc09d002e00ca091ce1d01f5005e04e80168243349407f8d2c823f3244613820b1925034606882a8823b0474659409d82020272062cc2901fe32b204ec3a504a2025c04e80c3023a32cc08f8cab02420ff4062412181e632b208fc3a5012e030c128809d023a32cc65683fd018a082c08f411d823a32ac65681a7023f07b4614411d81ce32b204ec101012e0da401b83a50202027208bc8f50f46208439589c480f301e4572810280f315041eb82c3071a01e42878b00822b313c0d38d4282230f8c1398126821f082c6994105875a14c407ec3ad04420f92011c0d5004503de17c814481eb0bdc0a240f385c60512078c2e9028903be1a6814481d70bc40a240e985de0512073c2e50289038616c814480470f0c01140d7879a008a06ac37300450126024854a810707a404140d1882e054a066c3df0c79000e0018aae8193000c3f440b380061c1a04ec00310b9026e00182da8133000c53e40718006209a036c0031571016e00189ce809b000c5334017800600ac00b8bea8073000c438403380062242015c0031d5100760018bea802b04d4001c05b013a005409286470b6a000c04c401580b601b409286510b06000c04b8859039606e4442400380060cf4158400380560f5400e805b00060b1403882550661000e01580030066013401c823b09da117c02c8293002a0672026c02b0006007404b804d01361074103409b8056000c02684b7006608ec4c4809b01650136090800280730ffc0158003028e3b5a019c02b0006051c27680f107fe0eba00ec0c908e2013401c8003024a191c2da805b012e01b406680331172007442b4033809a03346ea80390056000c11d8097058e00ca066c04d00da26fa064c04d00da2a8a05fc211153d013601c802b000608ec04b804d05860474096813f017e026c6c38032816701b40158097137e2b1c0194039974a00e443740998056025c27680b280b7000c09286470b6a0324015809709da016c04c8dd48193000c064802b028e1382064c245088900ae0e38141032a00ac563899e805700ac0e28039012e0da2059c05b0133043c0aa404d809a0262046c3b3004501b617d8195074e049432385b5111611b4036801d139101b60368417177d01b62368195074e0494323806d028e0b04532406d88da29ec1d3808d024a02cc236864f0ad2194444589c918d20eac131806d0c6a2a6a046c391016613b40468370816706541d381250c8e16d432280231e4a07c406484190165032606483a7028e0a92064c3a7024a191c0118605028a397c54340bf87aa0dea03fc07f004502d676e80228167132412740b1844604ec32c40a3855e051203dc0a303e60b54281830900f5028e2828265014605dc0bd82908147140c09c807b028a028c6ef82cf0601028e0f98265032e073a050c4b1022a2e8204fc4d90b990106165804104ce02d2040c3a50e4d007600e88fa806b00d405f407f806a047a036c035028501ae01a862e80cf00d46b9404f806a03ca005c0351d0d001e01a85168007000c04b8007023a04e40e14003800e02640058003009b02040e885948007001c04c800b000600ae04b80b08017001c04c800b028213b404b815501ee03ac48a400b812e002c27681551006251448987768017025c003814101320c3c5f681a11c8213bc326855f0c8e18cc27681550432208c3ec882110521a140fb8e1f16ba101c07a847b087a2d4401580a108762a3c083836306c2063c00585a908e238d423540198796008a003c09d1baa001c01b81ee800f001c27683b100320eba003c101009a0e1c0368141000e25a440e81f709963704052879e800f00d40a08263009a013c0a1802300ce257c5ae8647014a170c003874680cf00d4026804f04c6019c0a1802307a226dc1c38141121e036c14e8b5b030e2d32033c38703c5013e0a083870faa20640fb895f0c8e19146b280350b86131413181430fc2008c5478ee104ee3bdc23383b4809b0e1c01b88ee80970af40a240238222008a021c1f704e6083a011ca850046010c43f800313b9010e0d588cc804f0acc0a240238f16051401180431521008e40a80a3014a019c1f889270096008c6cd85fb037a13cc4898ead157e04740ec86470c8a193c0fd81fd07a61644307857f01ae036406a8027009a013c07380e10b0e162c2c48dff031e078403f80d105ae09f41f584928047008c4f8404b80ce0fc44938815014602941538455024a375c323864f0b2216d423a84490afe027c08e812307a6036402780ef01d201ac20485588087028c03383a50166025c06183a3004603f427e804314a203b42be80d9009609244a481f71bd20aac17982550199010e011809700ce0e9406180a3016603f41f88117008601340278249020a15f42eb861101aa032c064892312861f4c4d785531b8612441af86030c1a125c0fd857701d203842c3858d0b12063c29e82d7055a0a7c1ca833b07da01fc13a8284822f008c04b8067074a030c05180b301fa13f429880d90afa290c082c0b30b6a36943028553128503f612a8b65185207b428340bb84da) (ReplayFast.packedGroup 6 0x2c00f84fd198d007e2268009001605bc64f817b1936041c00f8ca703ae061c6638de1004216c441c8cc080532f0c00a401f801606040c180088037000444a88968017000400a801b012e002c657802b003e040c1d1805d00ee349a00fc015003e00a422e801f003600ac68f80d1167e104a014cd1f1a66039c693401f8056002c65781ed1882007c00a81ed1882038c5ed801b00a613e422e82cb061e013c0148c8c80bb00541d1845b020900ae00a800b00060e9402e808d178600aa02ec0150002017469383a506fa002c657801b03da310400f810301c6017c07087910ea2337404880af0ade15cc0cf8cd1090a02ec06e405f8002040c0718caf003e0df400d8cdd012202bc2b785730126334202ec05d003a014e69381ed00a5017600a83a50006002c0468ba90057006c053400b812e2f6c693802b0016011670e804a80170d2c0058c6e80573874029401b812e2f6c00d8c4110a603241a58c6f0056002e00a84f7083e002a00dc88f1c3a378402c81ed19a233c4657801b1a3e01140478d311a4e039c14a833f1a6605cc0c280051a1e201c08381d7035d016e1d28014806300044f08097006223641b487c7133d00c600a8031013e29a2018c03107220ea2018ca53005f0004790801480470e8c00a40198492005200bc103000300541288015005e008c00b80790062000403880970a66030c726845d06d2016c401881b10421f644148475004e133420281f70f722c5c655849b05960d8400c405b802a14cc00b80231c9a1174017807100be1e6c52e8a9712ce01740fb805b01d634ba02fc023150e009c23687a50046025c0008369071218342bd8071005e0a8a02ec07101a60fd2017c0150bd200bc79289be805f005404b80010046030c72b805f195e17a40178b1700e223ec2dc857f0ace01fc0508cab071211d4165805d003221d2050c023004e03ac06c877680ff01c40118a5d0f3620bc03dc0eb00b5017e00a85e9004600040a4405d80e2008c3958776806317e400a402f80e2025c01187e31036200c0fc802706d237a2000c01504ca000409484430a66140416e8dd4800f13342678a768003008c000800700be01744cf8007000200c402f802300ba01ec51b802f0bd2005203dc01509be008c132853300f6299443a8475033201fc52e405f802a000401884df02020994299874700be01ec3d2871308ea06643cd807f81420b7202fc76900461ddc06080a307ea18a4302805e800f1eac4e8802314d200540038070800304044dc8101000204043c94001802a01c40118a5b0a66016c059800080bb005403885330156016c2238000800f14cc055805b0e4200060008006806301743d5805d004600c4534807100fe029605580271bd101fe0fc81f7123100c600a805d0062117400a802300e214cc4b48a5d1caa01fa02ec0310202008c02e80b7017a297403880ed0c522a5c1f983df014902f602e8023020201c423a80a5059202f405989c3019a251205ec85108e601ec4cc40b788ba005202ec0150062117478c4031802a00c4132805d0caa0f6443740b380e2025c01180350e42296a009c7730025029600a853300fd01ee00a853300f6019a03ccae5002901c60388023002e0ea2038c015012e13747248a8880bf005404b80230a660e245ca807f06d1015e614820b195901461ef80d4806f005426e839c806b017c4754031802a12945794023802a094400a85330bca005401183a506b5008e01180310e2601c401b8003108a21ec4198b450f71008e01180318006151a011c01500620e340388037004600d422e82c3023a20c40528440806b0054011803700062b94038803500a223d446f805581c2380201ac47512ce206c5a28a74804700c401182c3016d008e00a8071074a04a406086f3002a0e9400180b50e8e008c06d8ce280630054038803700aa13dc22d80b3019e142406b8057011a00c401a4057802a015427e80cf074a02cc131818503ba116c0bf8de109ee14cc07f838f06de0d6c02c80bd085a003c182848b03460c5403c80ad00ae21ca07fce1d0165035e00a805509ee3922067c01500aa02cc0c284fd0ca502ce00a83a506b6005402a84fd0095029e0118d3080ab00541288ae500e200dc1d280a706b6012c00a8481091602d40b58055022d029e00a8af309522b941288247022607740ac4071802a0944038409d82d2039c62b408b811600b407480f118a1022e0458c5501e6316204ccd5301fe316a045c0eb0416353a038c01507ae0994299807106ba0f92038c0150a6613f4038897480f3349469a80f31a5901c603883d7095e048c1c74071802a0f5c132865500e213f40f680fa80e300541eb82650a660d74579406d80a630fc015c053005634aa00cc0191afd016e055808a809b005403c8544807300542408ab1140229dc33089c48067005426d84571625008e0118e8d0f29008e1f38022805700b4693402387be1dfa00ec45b002b025c00a851902aa008c01c4015802a000c1d7801d006601b4067802a8047005c00a8003075d005601580a7002a01c402680231302016a011c0990032008a04cc05b002a0264026809702aa02cc232400784ca035c003409b84161c0c656405380a6069c0788c4080a7043c6224039802a0272001c3a100060072004cc2d198e069c66040038742000c31c802a8007))) (q (ReplayFast.packedGroup 6 0x406080ff10d2025c000800d00b6030407f80070e4e0012003c00d0002049c00381730469001e0088007004e0aac0068001018203fc06e8483017e0484623400781f6003c00080c1001a0374005801101fe025c012830f0046030404b8007013e1c4c43d8889080a02ac4288ef1037616ca003c023000e0c3c209811b001a049c226802307e202ac23a86e1014e29d41af80e1070a1824301860d0a7e183c2c180f501ee0e5419a8089034a07ac143400f8016003400080c101fe212a005c00d0002030407f809700260204002c0010022001402d8097018632ac0f680570015001604b800d00b6030c06080ff024e009c37f80c51bc206140bf8173001e0012009c011001a000406080ff0042009c0178bd1002500be02d80c103da0b2c07d806680430004060800d01ba120c00880ff00b6008c05f8be100ce0b2c69280a3148228e40708d2c8023000402d801100620004060800d01ba016c07f848308222f84009c0671749004600080c1001a016c07f81c880030004006815d003a2e9c097400f801a088c651802103be3262000c00104720032000c3a90022000403782c3001e005c44781d48003004c008802f01c202dc000402f802600bc1f18d28805f004424187c1016e037c69681a701ce311c0f68d24802729fc53b80bb000e29ec23d8e71134d002e72b800a8023003404b80b8801f0d6c025400d801a0e4400880b7001e00bc2058427002614741d44013802202dc017801300660594036402f8022004c09c80b7005e223c009c011016e2fb47038038801b004400680bb00262fb4022402f8142044a009c0110272048c006c011001a003c0268011001a2fb409680b7024a102c0328505017a00f404a806a801b025c0068a770006004c3d18a6112da018447a4013802202dc0678ab0801b004405b80cf005e29fc00880b7019e003c001801300de02740068037008a016408680a10321011600880b70006004c01cc42b02be1d6a01bc011016e04e402c8424805f133401c80970022000c007802f0e7a2514452896101da00dc4ae402f816e09cc0228047005d011604b804511d5011e05b80cf00ba00dc3e04039802202dc04b894f11be00bc23d8a7a805f07dc1398e2313fa062c23f40118022024c008802f001e00e439e8793006e2baa022c0371cc900e600783a9005e003c00180110e7a024c3c9865b0f0500460178047001e025c028801118de0112008c00b002e038c28c809b0916014c6f081ed002200e463e40538d5605e428d8c46805f00a402987ab005e01544bc402f9556003c0378a7f005e093413c805e80df2a741aa8e8b0015017e007809707b201cc1ad833118de03e2029c0470f46014c0238097005225bc55088f703ee017c53b8003014a298a02fca57138d014e0078053014e0324280847508e6017c00b8067015d01760fb82731cc22cbc0c5831c808f011c5d24051801e0d6a023c04700a20d1402e834500e207b4050806e80e30d1405e801d00e2261c6f0808a80df007404b81910326056c037405d817a0074038850f0a1a01cc59f8ac9054231b407c4051801e0d6c0054047801e005a01ec00f075100de0288036801f011c02d8097001e01d402e8023007a01f403b8d1280fb025c02d800f018605e201ec05b012e003c03a803d002a178c02e8023010a001403e8d12810b378404b8d5902ca05ac05681cd0dd901f639280e1087239bc05d407580ba025c02d800f018632a202ec097002a016c007804f01860474647805d00ae0ff4005405d9bc200840bf818502e6326465181510009013e2f1803d04e6040c04380750165003e02d8023002a030404b8047001e04a402e807d016e3c5416580670ba60ff4027800b010a023c0b68d59015a035a047c097018201f405b800f0046011c02e812900b63c5416580670ba602840c440859a26082c61d407d801e0ff4036405d87fa012c007c1ed001d011e02d805c807303cc0748c891a5234ac0428555066a05cc2ac80470009003e02d8023002a0304007818500b203f4006807d07fa002c00881350072346a007c3fd1c3a3784415800e802334440798d12801f002c008888f001d004600a805b01b2344407480d1016e345a007cde100b2003c0068011011e06a409b408f8016378402d8097011e34446428ca919de0c6441680ab10cd023e00a8de101ae068c056400180022a6200dc01b114e023a058c0b1020a250209ec3db07ce2a72009c0b7025a004a09dc0bd003a220a04ec0b70461026609d809d013104ee6298d51034e353204fc88500ce291201cc0d5004e036a000c0010071021e0008086802b027c00a408181020052058c001016104d600082028267000412a40df81be0052098c163002904ae52c80148253000414d4127887e0052092c37f0029048e0008366822f000415a410f80021182082c0010275040e00081e682033adc00a40ff8fde0052075c00117910376398801481b700043d940d98002089a06bc0010eb10356000843481a72f8c00a40cf89020052066c525002903262958014818314c400a40bd89b6005205dc00113d502ce00089e0815f00044ed40a7800227ea050c00103e9024e00087548123000445f408f8002230a046c001140901fe000892c80f313f400a407187ca005202fc00110b5014e0008a0c805713ec00a401f802a) (q (ReplayFast.packedGroup 5 0x1c001800d0016008c00287830eee002404b87290e7a2f744d584ad02020da2005c00b001b001464b400b800600143c9877700521eac04b872900160024003873d01a6150409c81f704e60aac3d18e0500c6100423f81e90f06052c5a587fc8017001404940099e32001604b80070006002400280ab005229a40018005001202ac059800b128a07dc2d08cb109a236ac0078343001a08bc1168a5303ca010c0118107006a042c0778994801b000c004800501562c3c059400b8006001400480ab00520352002c00b0052001447f809111ea13440078e71115d002e00388a4801300240038097114a000c04b800911b2002c0118097000e002401488f9003623fc44d800d019636ec3018d650b7a147c11584790616304a006c00b0046025c00488de8017002404b8049002d00260058009000e01fa005c00b0f8e0024003891480170024014800712f100260018009016607dc6f482ab0246034c075400991da000c0148a691b4a16e42b3856903ee154c6f480290012008c00580611539002e03d83f4801300a40308a7e80070014095800700220024001800b07be02d2001c0110012000c00583db0169002e00080131a86352c0f680e71a79000e00880970006002400280bb14ee1e144a889a911c60a140ff84d50baa1c242eb85db041e053c05485c30ad202d412b83f302120ed2004c005044a002400780110006043c26986270169002600883f10012036c00b80b71c1a087405840098006001400883f1001202c409a8225018e005c0068001180e019c0054009800a0894008830f002a03640008359071a07b4063803f01ca002200ac30f00220fc40028003026a00fc10483551a99004e08a8d4a8023004402d81168023016c0018a711cae016c0cd805b14f2000454e80b5099e0d9409e85991a96351c29080f10232197a007c00f000e11ec4b8400f801e11ec1bc400f801e11ec046400f88f610c428c800f00221e940888e670f82016c208400f9b2a003a008c7a514f6399c0018410801f09cc2ec8284800301e4000400d80560002005c47501ad001600e800d002e005409980bd00b6002c002826703da008c09d80111c7a003c01d82b8801f01040074011800202f40068017002a3c22007c001002a006404b848900d230cc06181a3001e013c197801f023e21f40d8802d0416330a007c0c314de1bb465e8cb9194a0d0c0ed808302c1001600080bd001a005c0998015000a05bc599400d801e00340058ba4801b0004015800d00cd003e0058dd4801b02f428084ad1c79002e0988000800f00640004005800201e404580988003000400680cd1b7a08d2000c00b001a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21169 : (runProg 6 (evenMask 217) (s21169,get4 s21169 0) p21169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h79 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s21169 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5017 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1265 121),(R (R Z5644 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u80 Z2500 80),(R Z6636 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3696⟩,⟨⟨(R u7 Z335 7),Z5298,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5820 u56 56) u120 120),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2839,(R Z6983 u95 95),Z2839,Z2839⟩,Z4091⟩,⟨⟨(R u80 Z800 80),(R Z5418 u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1897,Z6072,Z1897,Z1897⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7595 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u84 Z1013 84),(R Z5511 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6406,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3439,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5048 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1340,(R Z5693 u100 100),Z1340,Z1340⟩,⟨Z2590,Z6712,Z2590,Z2590⟩,Z3754⟩,⟨⟨Z450,Z5322,Z450,Z450⟩,⟨(R u65 Z1692 65),Z5856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2951 121),Z7107,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4311⟩,⟨⟨Z882,Z5434,Z882,Z882⟩,⟨Z1951,Z6164,Z1951,Z1951⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7745 u28 28) u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4790 u76 76)⟩,⟨⟨Z1049,(R Z5549 u93 93),Z1049,Z1049⟩,⟨(R u108 Z2271 108),(R Z6456 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3501,(R (R Z4894 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5216,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1421,Z5738,Z1421,Z1421⟩,⟨(R Z2660 u99 99),(R Z6843 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3840⟩,⟨⟨(R Z488 u76 76),Z5350,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1746,Z5974,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7153 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4559⟩,⟨⟨Z907,Z5463,Z907,Z907⟩,⟨(R u7 Z1996 7),(R Z6226 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,(R (R Z7777 u95 95) u99 99),Z3326,Z3326⟩,(R Z4812 u76 76)⟩,⟨⟨Z1105,(R Z5576 u93 93),Z1105,Z1105⟩,⟨(R Z2342 u111 111),Z6514,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3589,Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5249 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1539 126),(R (R Z5780 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2722 54),Z6887,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3885⟩,⟨⟨(R Z625 u15 15),Z5388,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1791,Z6010,Z1791,Z1791⟩,⟨(R u121 Z3055 121),(R Z7383 u77 77),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4681 u56 56) u120 120)⟩,⟨⟨(R u84 Z997 84),(R (R Z5491 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2089 57),Z6356,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3380,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2406,(R Z6568 u28 28),Z2406,Z2406⟩,Z3621,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5024,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1277 121),(R Z5649 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2524 57),(R Z6652 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3712⟩,⟨⟨(R u7 Z341 7),(R (R Z5304 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u80 Z1646 80),Z5831,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120),(R (R Z6994 u28 28) u99 99),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120)⟩,Z4115⟩,⟨⟨(R u1 Z817 1),(R Z5422 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6092 u111 111),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3199 126),(R (R Z7645 u28 28) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4750 u76 76)⟩,⟨⟨(R u84 Z1017 84),(R Z5515 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6416 u95 95),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3446,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5055 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1361,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1361,Z1361⟩,⟨(R Z2608 u118 118),(R Z6738 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3759⟩,⟨⟨Z454,(R Z5327 u93 93),Z454,Z454⟩,⟨(R u65 Z1704 65),(R (R Z5860 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2956 121),(R (R Z7128 u28 28) u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4359 u56 56) u120 120)⟩,⟨⟨(R u84 Z891 84),Z5438,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1968,(R Z6184 u75 75),Z1968,Z1968⟩,⟨(R (R Z3261 u95 95) u111 111),(R (R (R Z7751 u28 28) u99 99) u111 111),(R (R Z3261 u95 95) u111 111),(R (R Z3261 u95 95) u111 111)⟩,(R (R (R Z4796 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5558 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6472,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3521,(R (R (R Z4901 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5222 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1429 84),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2664 u99 99),(R Z6848 u95 95),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3860⟩,⟨⟨Z497,(R Z5361 u100 100),Z497,Z497⟩,⟨Z1758,Z5984,Z1758,Z1758⟩,⟨(R u57 Z3021 57),(R (R Z7217 u28 28) u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4583⟩,⟨⟨Z915,Z5473,Z915,Z915⟩,⟨Z2041,(R Z6248 u77 77),Z2041,Z2041⟩,⟨Z3337,(R Z7789 u95 95),Z3337,Z3337⟩,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z1119,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1119,Z1119⟩,⟨(R u126 Z2380 126),Z6532,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3595,(R (R Z4949 u56 56) u120 120)⟩⟩,⟨⟨⟨Z269,Z5262,Z269,Z269⟩,⟨(R u126 Z1545 126),(R (R Z5787 u56 56) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2735,(R Z6892 u95 95),Z2735,Z2735⟩,(R Z3991 u76 76)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5396,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1824,Z6024,Z1824,Z1824⟩,⟨(R u121 Z3059 121),(R Z7503 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u84 Z1001 84),Z5498,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2099 57),(R Z6364 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3386,(R (R (R Z4856 u56 56) u76 76) u120 120)⟩,⟨⟨Z1182,(R Z5621 u117 117),Z1182,Z1182⟩,⟨Z2415,(R Z6584 u95 95),Z2415,Z2415⟩,Z3642,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5659 u100 100) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),Z6668,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩,⟨⟨(R u1 Z392 1),(R (R Z5310 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1654 u95 95),(R (R Z5835 u56 56) u120 120),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u57 Z2940 57),(R (R Z7046 u75 75) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4271⟩,⟨⟨(R u65 Z845 65),(R Z5426 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,Z6114,Z1925,Z1925⟩,⟨(R u126 Z3205 126),(R (R Z7733 u28 28) u95 95),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R u84 Z1021 84),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,Z3452,(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5204 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2613,Z6747,Z2613,Z2613⟩,Z3789⟩,⟨⟨Z472,(R Z5338 u93 93),Z472,Z472⟩,⟨Z1724,(R (R Z5867 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2960 121),(R (R Z7134 u28 28) u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4387 u93 93)⟩,⟨⟨Z897,Z5442,Z897,Z897⟩,⟨(R Z1976 u118 118),(R (R Z6196 u28 28) u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3302 126),(R (R Z7760 u28 28) u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4800 u76 76)⟩,⟨⟨(R u54 Z1080 54),(R (R Z5562 u93 93) u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6492,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3547,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1438 84),Z5753,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2669,(R Z6856 u99 99),Z2669,Z2669⟩,Z3864⟩,⟨⟨(R Z519 u15 15),Z5371,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1762 u100 100),(R Z5992 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3031 57),(R (R Z7252 u28 28) u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4611 u56 56) u120 120)⟩,⟨⟨(R Z938 u20 20),Z5480,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2053 u56 56),(R Z6264 u77 77),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3353,Z7810,Z3353,Z3353⟩,(R Z4833 u76 76)⟩,⟨⟨(R Z1127 u118 118),(R (R (R Z5585 u56 56) u93 93) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u126 Z2388 126),(R Z6540 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3611,Z4956⟩⟩,⟨⟨⟨Z292,Z5266,Z292,Z292⟩,⟨Z1557,(R (R Z5799 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6898 u111 111),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u80 Z689 80),Z5406,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7526 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u84 Z1005 84),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u121 Z2119 121),(R Z6374 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3413,(R Z4862 u76 76)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R (R Z5629 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2454,(R Z6602 u99 99),Z2454,Z2454⟩,Z3649,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5043 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1336,(R (R Z5676 u100 100) u117 117),Z1336,Z1336⟩,⟨(R u54 Z2567 54),Z6688,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3735⟩,⟨⟨(R (R Z436 u75 75) u77 77),Z5317,(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R u1 Z1672 1),(R (R Z5844 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2947 57),(R Z7085 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4291⟩,⟨⟨(R u65 Z856 65),(R Z5430 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6138,Z1937,Z1937⟩,⟨Z3211,(R (R Z7740 u28 28) u95 95),Z3211,Z3211⟩,(R Z4784 u76 76)⟩,⟨⟨Z1032,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1032,Z1032⟩,⟨(R Z2213 u44 44),Z6444,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3489,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5208 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1390 u75 75) u95 95),Z5719,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩,Z3830⟩,⟨⟨Z484,Z5346,Z484,Z484⟩,⟨Z1735,(R (R Z5872 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2964 121),(R (R Z7142 u95 95) u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u84 Z903 84),(R Z5453 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1990 7),(R (R Z6208 u75 75) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,(R (R Z7769 u95 95) u99 99),Z3318,Z3318⟩,(R Z4808 u76 76)⟩,⟨⟨(R u54 Z1089 54),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6502,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3569,(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R Z5243 u117 117),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5767,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u84 Z2696 84),(R Z6867 u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3880⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5379 u56 56) u120 120),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1773,(R Z6002 u99 99),Z1773,Z1773⟩,⟨(R u121 Z3045 121),(R Z7285 u75 75),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4635 u117 117)⟩,⟨⟨(R u84 Z945 84),(R Z5484 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R Z6284 u77 77) u111 111),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120)⟩,Z3372,(R Z4837 u76 76)⟩,⟨⟨(R u7 Z1137 7),(R Z5597 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2394 126),(R Z6550 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3616,(R (R Z4963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5276,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1577 u15 15),Z5810,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩,Z4059⟩,⟨⟨(R Z703 u77 77),(R (R (R Z5412 u56 56) u117 117) u120 120),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R Z1842 u44 44),Z6056,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u108 Z3114 108),(R (R Z7590 u28 28) u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4741 u76 76)⟩,⟨⟨(R u84 Z1009 84),(R (R Z5507 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u121 Z2126 121),(R Z6392 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427,(R Z4866 u76 76)⟩,⟨⟨(R u57 Z1242 57),(R Z5639 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u80 Z2495 80),Z6622,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3670,(R (R Z5009 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5018 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1270 121),Z5646,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2507,(R (R Z6644 u99 99) u111 111),Z2507,Z2507⟩,Z3707⟩,⟨⟨(R u7 Z337 7),(R Z5299 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5823,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z6987,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩,Z4099⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R Z5419 u93 93) u100 100),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1902,(R Z6076 u99 99),Z1902,Z1902⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u84 Z1014 84),(R Z5512 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6408,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3441,(R (R (R Z4873 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,(R (R Z5694 u100 100) u117 117),Z1341,Z1341⟩,⟨Z2596,Z6713,Z2596,Z2596⟩,Z3756⟩,⟨⟨Z451,(R Z5323 u117 117),Z451,Z451⟩,⟨(R u65 Z1694 65),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2953 121),(R Z7118 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4315 u93 93)⟩,⟨⟨Z884,Z5435,Z884,Z884⟩,⟨Z1954,Z6168,Z1954,Z1954⟩,⟨(R Z3258 u111 111),(R Z7746 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩,(R Z4793 u76 76)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5550 u93 93),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u108 Z2274 108),(R Z6460 u95 95),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3505,(R (R (R Z4895 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5218 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1422 84),(R Z5739 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2661,(R (R Z6845 u28 28) u111 111),Z2661,Z2661⟩,Z3854⟩,⟨⟨(R Z489 u76 76),Z5351,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1755,Z5976,Z1755,Z1755⟩,⟨Z3018,(R Z7156 u99 99),Z3018,Z3018⟩,(R Z4575 u117 117)⟩,⟨⟨Z908,Z5465,Z908,Z908⟩,⟨(R u7 Z1997 7),(R Z6232 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3327,(R (R (R Z7779 u95 95) u99 99) u111 111),Z3327,Z3327⟩,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z1110,(R (R Z5577 u93 93) u117 117),Z1110,Z1110⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6524 u111 111),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,Z3591,Z4946⟩⟩,⟨⟨⟨Z247,(R (R Z5254 u100 100) u117 117),Z247,Z247⟩,⟨(R u126 Z1541 126),Z5782,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u54 Z2723 54),Z6888,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3886⟩,⟨⟨Z652,Z5389,Z652,Z652⟩,⟨Z1819,Z6012,Z1819,Z1819⟩,⟨(R u121 Z3056 121),(R (R Z7389 u77 77) u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4687⟩,⟨⟨(R u84 Z998 84),Z5493,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2091 57),Z6358,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3382,(R Z4849 u76 76)⟩,⟨⟨(R u7 Z1146 7),Z5615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2407,(R Z6572 u95 95),Z2407,Z2407⟩,Z3632,(R (R (R Z4976 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5025 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1282 u93 93),(R (R Z5650 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2535 121),Z6654,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u80 Z1649 80),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),(R Z6995 u28 28),(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5423 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6094,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z3200 126),(R Z7651 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4768 u76 76)⟩,⟨⟨(R u84 Z1018 84),(R Z5516 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z2164 108),Z6418,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3447,(R (R (R Z4880 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5196 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1362 u28 28),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2610,(R Z6739 u95 95),Z2610,Z2610⟩,Z3760⟩,⟨⟨Z456,(R Z5330 u93 93),Z456,Z456⟩,⟨Z1712,(R (R Z5861 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2957 121),(R Z7129 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4367⟩,⟨⟨(R u84 Z892 84),(R Z5439 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1971 u118 118),(R Z6188 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3291 126),(R (R Z7752 u28 28) u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4797 u76 76)⟩,⟨⟨Z1076,(R Z5559 u93 93),Z1076,Z1076⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6476,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3524,(R (R (R Z4902 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5227 u93 93),Z141,Z141⟩,⟨(R u84 Z1431 84),(R Z5748 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2665 u99 99),(R (R Z6849 u95 95) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3861⟩,⟨⟨Z503,Z5367,Z503,Z503⟩,⟨(R Z1759 u100 100),Z5986,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z3022 57),(R (R Z7228 u28 28) u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4587⟩,⟨⟨Z917,Z5476,Z917,Z917⟩,⟨Z2043,(R Z6252 u77 77),Z2043,Z2043⟩,⟨Z3341,(R (R Z7794 u95 95) u111 111),Z3341,Z3341⟩,(R (R Z4825 u76 76) u93 93)⟩,⟨⟨(R Z1124 u118 118),(R (R Z5582 u93 93) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u126 Z2382 126),(R (R Z6534 u28 28) u95 95),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3596,Z4950⟩⟩,⟨⟨⟨Z270,Z5263,Z270,Z270⟩,⟨(R u126 Z1546 126),(R Z5792 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2745 u61 61),Z6893,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5400 u56 56) u120 120),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1825,Z6028,Z1825,Z1825⟩,⟨(R u121 Z3060 121),(R Z7512 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4727 u56 56) u120 120)⟩,⟨⟨(R u84 Z1002 84),(R Z5499 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2112 121),(R Z6368 u95 95),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3388,(R Z4857 u76 76)⟩,⟨⟨Z1184,(R (R Z5622 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2418,(R (R Z6592 u95 95) u111 111),Z2418,Z2418⟩,Z3644,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5031,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5660 u56 56) u100 100) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),Z6672,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩,⟨⟨(R u1 Z398 1),(R (R Z5311 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,(R (R Z5836 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u57 Z2941 57),(R Z7048 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4275⟩,⟨⟨(R u65 Z847 65),(R (R Z5427 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z6124,Z1928,Z1928⟩,⟨(R u126 Z3206 126),(R (R (R Z7734 u28 28) u95 95) u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4781 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z1022 84),(R (R Z5530 u93 93) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2207,Z6430,Z2207,Z2207⟩,Z3454,(R (R (R Z4886 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5205 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1366 u28 28),(R Z5707 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2619,(R (R Z6757 u75 75) u99 99),Z2619,Z2619⟩,Z3803⟩,⟨⟨Z473,(R Z5339 u93 93),Z473,Z473⟩,⟨Z1726,Z5868,Z1726,Z1726⟩,⟨(R u121 Z2961 121),(R Z7135 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4391 u93 93)⟩,⟨⟨Z899,(R (R Z5450 u100 100) u117 117),Z899,Z899⟩,⟨(R u7 Z1984 7),(R (R Z6200 u75 75) u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3303 126),(R Z7761 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4803 u76 76)⟩,⟨⟨Z1082,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1082,Z1082⟩,⟨Z2295,(R Z6494 u28 28),Z2295,Z2295⟩,Z3563,Z4927⟩⟩,⟨⟨⟨Z163,(R Z5234 u93 93),Z163,Z163⟩,⟨(R Z1443 u76 76),(R (R Z5758 u56 56) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2674,Z6858,Z2674,Z2674⟩,Z3866⟩,⟨⟨Z548,Z5376,Z548,Z548⟩,⟨Z1763,(R Z5996 u95 95),Z1763,Z1763⟩,⟨(R u57 Z3032 57),(R (R (R Z7254 u28 28) u75 75) u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4619⟩,⟨⟨(R Z940 u20 20),Z5481,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2054 u56 56),(R (R Z6268 u77 77) u99 99),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3355,(R Z7825 u99 99),Z3355,Z3355⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R Z1128 u118 118),(R Z5586 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u126 Z2390 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3613,Z4958⟩⟩,⟨⟨⟨Z293,Z5267,Z293,Z293⟩,⟨Z1560,Z5802,Z1560,Z1560⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6899,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u80 Z692 80),Z5407,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1834,Z6048,Z1834,Z1834⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7578 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4738 u76 76)⟩,⟨⟨(R u84 Z1006 84),(R Z5504 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 Z2121 121),(R Z6376 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3422,(R Z4863 u76 76)⟩,⟨⟨(R u84 Z1219 84),Z5630,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6610,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3651,(R (R Z4998 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5044 u56 56) u120 120),Z35,Z35⟩,⟨Z1337,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1337,Z1337⟩,⟨Z2576,(R Z6704 u111 111),Z2576,Z2576⟩,Z3737⟩,⟨⟨Z440,Z5318,Z440,Z440⟩,⟨(R u1 Z1677 1),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7090,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4301 u56 56) u120 120)⟩,⟨⟨Z859,(R Z5431 u100 100),Z859,Z859⟩,⟨(R u54 Z1940 54),(R Z6142 u99 99),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3231,(R (R Z7741 u28 28) u99 99),Z3231,Z3231⟩,(R (R Z4785 u76 76) u93 93)⟩,⟨⟨Z1044,(R Z5541 u93 93),Z1044,Z1044⟩,⟨(R Z2214 u44 44),Z6448,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3491,(R (R (R Z4891 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5209,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1391 u75 75),(R (R Z5722 u56 56) u120 120),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2634,(R (R Z6839 u28 28) u95 95),Z2634,Z2634⟩,Z3833⟩,⟨⟨Z485,Z5347,Z485,Z485⟩,⟨Z1738,Z5954,Z1738,Z1738⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7143 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4483 u100 100)⟩,⟨⟨(R u84 Z904 84),Z5458,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1992 7),(R Z6212 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,(R Z7771 u95 95),Z3319,Z3319⟩,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u54 Z1092 54),(R Z5571 u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6506 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3570,Z4937⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5244 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5771 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u84 Z2701 84),Z6876,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3881⟩,⟨⟨Z609,Z5380,Z609,Z609⟩,⟨Z1787,(R Z6004 u99 99),Z1787,Z1787⟩,⟨(R u121 Z3046 121),(R (R Z7322 u28 28) u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4637 u56 56) u120 120)⟩,⟨⟨(R u84 Z947 84),(R (R Z5485 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R Z6288 u77 77),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,Z3373,(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2402,(R Z6552 u28 28),Z2402,Z2402⟩,Z3618,Z4965⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5282 u56 56) u120 120),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1578 u15 15),(R (R (R Z5811 u56 56) u117 117) u120 120),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2836,(R Z6972 u28 28),Z2836,Z2836⟩,(R Z4067 u93 93)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z5414 u117 117),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z1879,Z6058,Z1879,Z1879⟩,⟨(R u108 Z3116 108),(R Z7591 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4742 u76 76)⟩,⟨⟨(R u84 Z1010 84),Z5508,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2128 121),Z6394,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3428,(R Z4867 u76 76)⟩,⟨⟨(R u57 Z1244 57),(R (R Z5640 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2497 108),Z6628,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3675,Z5013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5019,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2509 57),(R Z6646 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R u7 Z338 7),(R (R Z5300 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5825 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z6992 u28 28) u95 95),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,(R (R Z4109 u56 56) u120 120)⟩,⟨⟨Z811,(R Z5420 u93 93),Z811,Z811⟩,⟨(R (R Z1919 u69 69) u103 103),Z6080,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z3195 126),(R Z7633 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R (R Z4748 u56 56) u76 76) u120 120)⟩,⟨⟨(R u84 Z1015 84),(R Z5513 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6410 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3443,(R Z4875 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5053 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1355,Z1355⟩,⟨Z2602,Z6726,Z2602,Z2602⟩,Z3757⟩,⟨⟨Z452,(R (R Z5324 u56 56) u120 120),Z452,Z452⟩,⟨(R u65 Z1695 65),(R Z5858 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2954 121),(R Z7119 u95 95),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4331⟩,⟨⟨(R Z887 u20 20),Z5436,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1957,(R (R Z6172 u75 75) u77 77),Z1957,Z1957⟩,⟨(R Z3259 u95 95),(R Z7747 u28 28),(R Z3259 u95 95),(R Z3259 u95 95)⟩,(R Z4794 u76 76)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5551 u93 93),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u108 Z2280 108),Z6464,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3506,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5219 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1425 84),(R (R Z5740 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2662 u99 99),(R Z6846 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3858⟩,⟨⟨(R Z490 u76 76),(R Z5353 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1756,Z5978,Z1756,Z1756⟩,⟨(R u57 Z3019 57),(R Z7157 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4577 u56 56) u120 120)⟩,⟨⟨Z909,(R (R Z5470 u56 56) u120 120),Z909,Z909⟩,⟨Z2030,(R Z6240 u77 77),Z2030,Z2030⟩,⟨Z3328,(R (R Z7780 u95 95) u99 99),Z3328,Z3328⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z1114,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1114,Z1114⟩,⟨(R (R Z2345 u77 77) u111 111),Z6526,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,Z3593,Z4947⟩⟩,⟨⟨⟨Z267,(R (R (R Z5255 u56 56) u100 100) u120 120),Z267,Z267⟩,⟨(R u126 Z1542 126),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u54 Z2726 54),Z6890,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z3975 u76 76)⟩,⟨⟨Z657,(R (R Z5394 u56 56) u120 120),Z657,Z657⟩,⟨Z1821,(R Z6020 u111 111),Z1821,Z1821⟩,⟨(R u121 Z3057 121),(R Z7491 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u84 Z999 84),(R Z5495 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2095 57),Z6360,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384,(R Z4853 u76 76)⟩,⟨⟨(R u7 Z1148 7),Z5616,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2412,(R (R Z6576 u95 95) u99 99),Z2412,Z2412⟩,Z3633,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5026 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1288,(R (R Z5651 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u121 Z2541 121),Z6656,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩,⟨⟨Z387,(R Z5308 u117 117),Z387,Z387⟩,⟨(R u80 Z1651 80),(R Z5833 u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z6996 u28 28),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z4247⟩,⟨⟨(R u65 Z840 65),(R Z5424 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6100,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3202 126),(R (R Z7688 u28 28) u95 95),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u84 Z1019 84),(R Z5519 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z2177 108),(R Z6422 u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3449,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5197,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1363 u28 28),(R (R Z5703 u100 100) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2611 u118 118),Z6743,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3762⟩,⟨⟨Z459,(R Z5332 u93 93),Z459,Z459⟩,⟨Z1714,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1714,Z1714⟩,⟨(R u121 Z2958 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R u84 Z894 84),(R (R Z5440 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1974 u118 118),(R Z6190 u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3293 126),(R (R Z7753 u28 28) u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4798 u76 76)⟩,⟨⟨Z1077,(R Z5560 u93 93),Z1077,Z1077⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6484 u111 111),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3545,(R Z4903 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z5229 u93 93),Z156,Z156⟩,⟨Z1433,(R (R Z5750 u56 56) u120 120),Z1433,Z1433⟩,⟨Z2666,(R Z6851 u95 95),Z2666,Z2666⟩,Z3862⟩,⟨⟨(R Z514 u15 15),(R Z5369 u117 117),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1760 u100 100),Z5988,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z3029 57),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4591⟩,⟨⟨Z932,(R Z5477 u117 117),Z932,Z932⟩,⟨Z2048,(R (R Z6256 u28 28) u77 77),Z2048,Z2048⟩,⟨Z3351,(R Z7798 u99 99),Z3351,Z3351⟩,(R Z4828 u76 76)⟩,⟨⟨(R Z1125 u118 118),(R (R Z5583 u93 93) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u126 Z2384 126),(R (R Z6536 u28 28) u95 95),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3609,Z4951⟩⟩,⟨⟨⟨Z290,(R Z5264 u117 117),Z290,Z290⟩,⟨Z1554,(R (R Z5793 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6894 u99 99),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4011 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5404 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1828,(R Z6036 u75 75),Z1828,Z1828⟩,⟨Z3071,(R Z7513 u95 95),Z3071,Z3071⟩,(R Z4734 u76 76)⟩,⟨⟨(R u84 Z1003 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2115 121),Z6370,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3390,(R Z4859 u76 76)⟩,⟨⟨(R Z1203 u20 20),Z5624,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2425 u15 15),(R Z6596 u95 95),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3645,(R (R Z4988 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5033 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1317,(R Z5661 u100 100),Z1317,Z1317⟩,⟨(R Z2556 u117 117),(R Z6680 u111 111),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3722⟩,⟨⟨(R u65 Z421 65),(R Z5313 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z5837,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2945 57),Z7083,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4279⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6126,Z1931,Z1931⟩,⟨(R u126 Z3209 126),(R (R Z7736 u28 28) u95 95),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4782 u76 76)⟩,⟨⟨Z1023,(R (R Z5531 u93 93) u100 100),Z1023,Z1023⟩,⟨(R Z2210 u44 44),(R Z6440 u111 111),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3456,(R Z4888 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1388 u75 75) u95 95),Z5711,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2620,(R Z6762 u75 75),Z2620,Z2620⟩,Z3806⟩,⟨⟨Z476,Z5342,Z476,Z476⟩,⟨Z1729,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2962 121),(R Z7136 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1986 7),(R Z6204 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3306 126),(R Z7762 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4805 u76 76)⟩,⟨⟨(R u54 Z1083 54),(R Z5564 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2308,(R Z6496 u28 28),Z2308,Z2308⟩,Z3564,Z4931⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5238,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1461,(R (R Z5765 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2680,Z6861,Z2680,Z2680⟩,Z3868⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z5377,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1764 u100 100),Z5998,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z3033 57),(R (R Z7256 u28 28) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4623⟩,⟨⟨(R Z941 u20 20),Z5482,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6272 u77 77),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,Z3357,(R (R (R Z4835 u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2391 126),(R (R Z6544 u28 28) u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3614,Z4960⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5274 u56 56) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1562,(R (R Z5804 u56 56) u120 120),Z1562,Z1562⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6949 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4027 u76 76)⟩,⟨⟨(R u80 Z693 80),(R (R Z5409 u56 56) u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7588 u28 28) u95 95),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u84 Z1007 84),(R Z5505 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2123 121),Z6380,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3424,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z5631,(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6612,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3656,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5046,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1338,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1338,Z1338⟩,⟨(R u54 Z2579 54),(R Z6708 u111 111),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3738⟩,⟨⟨Z443,Z5319,Z443,Z443⟩,⟨(R u1 Z1678 1),(R (R Z5851 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2949 121),(R Z7097 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4303 u56 56) u120 120)⟩,⟨⟨Z864,Z5432,Z864,Z864⟩,⟨(R u54 Z1943 54),(R Z6160 u111 111),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7742 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4786 u76 76)⟩,⟨⟨Z1046,(R Z5543 u93 93),Z1046,Z1046⟩,⟨(R (R (R Z2241 u75 75) u99 99) u111 111),Z6450,(R (R (R Z2241 u75 75) u99 99) u111 111),(R (R (R Z2241 u75 75) u99 99) u111 111)⟩,Z3498,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5210 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1392 u75 75) u95 95),(R (R Z5729 u56 56) u120 120),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨Z2635,(R Z6840 u28 28),Z2635,Z2635⟩,Z3835⟩,⟨⟨Z486,(R Z5348 u117 117),Z486,Z486⟩,⟨Z1743,(R Z5964 u75 75),Z1743,Z1743⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7144 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4523⟩,⟨⟨(R u84 Z905 84),(R Z5460 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1993 7),(R Z6216 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,(R (R Z7773 u95 95) u111 111),Z3321,Z3321⟩,(R (R (R Z4810 u56 56) u76 76) u120 120)⟩,⟨⟨Z1103,(R Z5572 u93 93),Z1103,Z1103⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6508 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3572,Z4939⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5246,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5776 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u84 Z2707 84),(R Z6884 u75 75),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3882⟩,⟨⟨(R Z620 u15 15),Z5381,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨(R u121 Z3047 121),(R (R Z7357 u28 28) u77 77),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u84 Z952 84),Z5487,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,(R Z6292 u77 77),Z2083,Z2083⟩,Z3375,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R u7 Z1141 7),Z5607,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2403,(R (R Z6560 u28 28) u111 111),Z2403,Z2403⟩,Z3619,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5284,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1579 u15 15),(R (R Z5814 u56 56) u120 120),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2837,(R Z6973 u95 95),Z2837,Z2837⟩,Z4083⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R (R Z5415 u56 56) u120 120),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨(R u108 Z3117 108),(R Z7592 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4743 u76 76)⟩,⟨⟨(R u84 Z1011 84),(R (R Z5509 u93 93) u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2136,Z6400,Z2136,Z2136⟩,Z3433,(R Z4868 u76 76)⟩,⟨⟨(R u57 Z1245 57),Z5642,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z6632 u99 99),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3689,Z5015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5020,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1276 121),(R Z5648 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2518 57),(R Z6648 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩,⟨⟨(R u7 Z340 7),Z5301,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5829 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),(R Z6993 u28 28),(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z5421 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6082,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3198 126),(R Z7634 u95 95),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4749 u76 76)⟩,⟨⟨(R u84 Z1016 84),(R Z5514 u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6412 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3445,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5054 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,(R Z5696 u100 100),Z1358,Z1358⟩,⟨(R Z2607 u118 118),(R Z6731 u75 75),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3758⟩,⟨⟨Z453,Z5326,Z453,Z453⟩,⟨(R u65 Z1703 65),(R Z5859 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2955 121),Z7123,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4335⟩,⟨⟨(R Z888 u20 20),Z5437,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1963,(R Z6180 u75 75),Z1963,Z1963⟩,⟨(R (R Z3260 u95 95) u111 111),(R (R Z7749 u28 28) u99 99),(R (R Z3260 u95 95) u111 111),(R (R Z3260 u95 95) u111 111)⟩,(R (R Z4795 u76 76) u117 117)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z5556 u56 56) u93 93) u120 120),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6468 u99 99),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3519,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5221,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1427,(R (R Z5744 u56 56) u120 120),Z1427,Z1427⟩,⟨(R Z2663 u99 99),(R Z6847 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3859⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5360 u56 56) u100 100) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1757,Z5980,Z1757,Z1757⟩,⟨(R u57 Z3020 57),Z7165,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4579 u56 56) u120 120)⟩,⟨⟨Z910,Z5472,Z910,Z910⟩,⟨Z2035,(R Z6244 u77 77),Z2035,Z2035⟩,⟨Z3333,(R (R Z7788 u95 95) u111 111),Z3333,Z3333⟩,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120)⟩,⟨⟨Z1116,(R Z5580 u93 93),Z1116,Z1116⟩,⟨(R u126 Z2377 126),Z6528,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3594,(R Z4948 u117 117)⟩⟩,⟨⟨⟨Z268,Z5258,Z268,Z268⟩,⟨(R u126 Z1544 126),(R (R Z5786 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2732,(R Z6891 u28 28),Z2732,Z2732⟩,(R Z3983 u76 76)⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5395,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1822,Z6022,Z1822,Z1822⟩,⟨(R u121 Z3058 121),(R Z7502 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4715 u117 117)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5496 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z2097 57),(R Z6362 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3385,(R (R Z4855 u76 76) u117 117)⟩,⟨⟨(R u7 Z1149 7),Z5620,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2413,(R Z6580 u95 95),Z2413,Z2413⟩,Z3635,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5029,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5652,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),(R Z6664 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩,⟨⟨(R u1 Z389 1),(R Z5309 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u80 Z1652 80),(R Z5834 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2939 57),(R (R Z7043 u28 28) u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4267 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5425 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z6104 u75 75),Z1924,Z1924⟩,⟨(R u126 Z3203 126),(R Z7692 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4774 u76 76)⟩,⟨⟨(R u84 Z1020 84),(R (R Z5524 u93 93) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2187,(R Z6424 u99 99),Z2187,Z2187⟩,Z3451,(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5198,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2612 u118 118),(R Z6745 u111 111),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3763⟩,⟨⟨Z462,(R (R (R Z5337 u56 56) u93 93) u120 120),Z462,Z462⟩,⟨Z1723,(R (R Z5866 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u121 Z2959 121),(R Z7132 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4383 u93 93)⟩,⟨⟨Z895,Z5441,Z895,Z895⟩,⟨(R Z1975 u118 118),(R Z6192 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3294 126),(R Z7754 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z1079,(R Z5561 u93 93),Z1079,Z1079⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6486,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3546,Z4921⟩⟩,⟨⟨⟨Z159,(R (R Z5231 u93 93) u117 117),Z159,Z159⟩,⟨(R u84 Z1435 84),(R (R Z5751 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2668,(R (R Z6853 u95 95) u111 111),Z2668,Z2668⟩,Z3863⟩,⟨⟨(R Z515 u15 15),(R (R Z5370 u56 56) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1761 u100 100),(R Z5990 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z3030 57),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4595⟩,⟨⟨Z935,(R (R Z5478 u56 56) u120 120),Z935,Z935⟩,⟨Z2052,(R (R Z6260 u77 77) u95 95),Z2052,Z2052⟩,⟨Z3352,(R Z7801 u99 99),Z3352,Z3352⟩,(R Z4830 u76 76)⟩,⟨⟨(R Z1126 u118 118),(R (R (R Z5584 u56 56) u93 93) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u126 Z2386 126),(R Z6538 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3610,Z4953⟩⟩,⟨⟨⟨Z291,(R (R Z5265 u56 56) u120 120),Z291,Z291⟩,⟨Z1555,Z5795,Z1555,Z1555⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6896,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4015 u76 76)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5405 u56 56) u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1830,(R Z6040 u77 77),Z1830,Z1830⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7522 u28 28) u95 95),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u84 Z1004 84),Z5502,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2117 121),Z6372,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3412,(R Z4860 u76 76)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z5628 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2427 u15 15),(R Z6600 u95 95),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3647,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5034,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1322,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1322,Z1322⟩,⟨Z2560,Z6682,Z2560,Z2560⟩,Z3733⟩,⟨⟨(R u65 Z422 65),Z5314,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),(R (R Z5840 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2946 57),Z7084,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4283⟩,⟨⟨(R u65 Z854 65),(R Z5429 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u54 Z1936 54),(R Z6132 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7739 u28 28) u95 95),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R Z4783 u76 76)⟩,⟨⟨Z1025,(R Z5534 u93 93),Z1025,Z1025⟩,⟨(R Z2212 u44 44),Z6442,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3458,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5207,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1389 u95 95),(R (R Z5714 u56 56) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2623,(R Z6773 u77 77),Z2623,Z2623⟩,Z3823⟩,⟨⟨Z483,Z5344,Z483,Z483⟩,⟨Z1734,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1734,Z1734⟩,⟨(R u121 Z2963 121),(R (R Z7138 u95 95) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z5452 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1987 7),(R (R Z6206 u75 75) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3315 u120 120),(R Z7768 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R Z4807 u76 76)⟩,⟨⟨Z1088,(R Z5565 u93 93),Z1088,Z1088⟩,⟨Z2310,(R Z6500 u95 95),Z2310,Z2310⟩,Z3566,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5241,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5766,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2694,(R Z6864 u99 99),Z2694,Z2694⟩,Z3875⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5378 u117 117),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1767,Z6000,Z1767,Z1767⟩,⟨(R u57 Z3034 57),(R Z7270 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4627⟩,⟨⟨(R Z942 u20 20),Z5483,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z6276 u77 77),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3359,(R Z4836 u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z5596 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2393 126),(R Z6548 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3615,Z4961⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5275,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1566,(R (R Z5808 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6950 u95 95),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨Z696,Z5411,Z696,Z696⟩,⟨(R Z1839 u44 44),Z6054,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7589 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4740 u76 76)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5506 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2125 121),Z6382,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3425,(R (R (R Z4865 u56 56) u76 76) u120 120)⟩,⟨⟨(R u57 Z1239 57),Z5637,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z6620 u111 111),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3663,(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5047 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1339,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1339,Z1339⟩,⟨Z2589,Z6710,Z2589,Z2589⟩,Z3741⟩,⟨⟨Z446,Z5321,Z446,Z446⟩,⟨Z1680,(R (R Z5854 u56 56) u120 120),Z1680,Z1680⟩,⟨(R u121 Z2950 121),Z7102,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4307⟩,⟨⟨Z881,Z5433,Z881,Z881⟩,⟨(R Z1946 u46 46),Z6162,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7743 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4787 u76 76) u100 100)⟩,⟨⟨Z1047,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1047,Z1047⟩,⟨(R u108 Z2269 108),Z6452,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3500,(R Z4893 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1393 u75 75) u95 95),Z5730,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z2637,(R (R Z6841 u28 28) u99 99),Z2637,Z2637⟩,Z3837⟩,⟨⟨(R Z487 u76 76),(R (R Z5349 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1744,(R Z5968 u77 77),Z1744,Z1744⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7150,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4547⟩,⟨⟨(R u84 Z906 84),(R (R Z5461 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1995 7),(R (R Z6224 u75 75) u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R Z7774 u95 95),Z3325,Z3325⟩,(R Z4811 u76 76)⟩,⟨⟨Z1104,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1104,Z1104⟩,⟨(R (R Z2320 u46 46) u61 61),Z6512,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3575,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5247 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1473 u61 61),Z5778,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6885 u77 77),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3883⟩,⟨⟨(R Z621 u15 15),(R (R Z5387 u56 56) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1790,Z6008,Z1790,Z1790⟩,⟨(R u121 Z3048 121),(R (R Z7377 u77 77) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4667⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5490 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2086 57),Z6354,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3378,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u7 Z1143 7),Z5611,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2404,(R Z6562 u28 28),Z2404,Z2404⟩,Z3620,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5289 u56 56) u120 120),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1606,(R (R Z5815 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2838,(R Z6982 u28 28),Z2838,Z2838⟩,Z4087⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R (R Z5416 u56 56) u120 120),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z1894,(R Z6068 u95 95),Z1894,Z1894⟩,⟨Z3119,(R (R Z7594 u28 28) u111 111),Z3119,Z3119⟩,(R Z4745 u76 76)⟩,⟨⟨(R u84 Z1012 84),(R Z5510 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2145,Z6404,Z2145,Z2145⟩,Z3437,(R Z4869 u76 76)⟩,⟨⟨(R u57 Z1248 57),(R Z5643 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z6634 u99 99),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3691,Z5016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21169 ok21169)
