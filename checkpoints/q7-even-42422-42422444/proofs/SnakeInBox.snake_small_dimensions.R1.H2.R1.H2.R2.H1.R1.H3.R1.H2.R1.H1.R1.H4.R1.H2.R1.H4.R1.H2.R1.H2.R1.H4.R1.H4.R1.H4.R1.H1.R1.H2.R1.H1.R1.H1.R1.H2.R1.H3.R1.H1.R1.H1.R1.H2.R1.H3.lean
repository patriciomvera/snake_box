import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29965 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 8560199086184591867974) (lf 155653)) (node (lf 2751782921) (lf 11543756844) (lf 2751782921) (lf 2751782921)) (node (lf 131956429430928) (lf 1080980466318475348) (lf 131956429430928) (lf 131956429430928)) (node (lf 1126035161941164210) (lf 7674737322161552801800) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1400971) (lf 954846690597830680) (lf 1400971) (lf 1400971)) (node (lf 909351) (lf 918833286741590068) (lf 909351) (lf 909351)) (node (lf 53332287348809) (lf 1130494775062216712) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309861) (lf 8781532961585907662860) (lf 3309861) (lf 3309861))) (node (node (lf 99516339626117) (lf 864776895194464284) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523341883) (lf 123159530176596) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179345) (lf 1130512369261789222) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539301) (lf 7453232287984164061210) (lf 3539301) (lf 3539301))) (node (node (lf 121506572230805) (lf 837761898123837480) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964745) (lf 1008911876358930496) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 6493929528659879837704) (lf 131407411765419) (lf 131407411765419)) (node (lf 12886007872) (lf 8560199068592405823526) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 1335435) (lf 8633832914803465977880) (lf 8781650092559614853200) (lf 1335435)) (node (lf 128104984289447) (lf 8486457131592242069548) (lf 128104984289447) (lf 128104984289447)) (node (lf 1531272257522515988) (lf 1008923972731666518) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056379) (lf 5534689831825006821388) (lf 2056379) (lf 2056379))) (node (node (lf 7527046280383705464964) (lf 1035911484024848408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607913) (lf 8855473082258443518004) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794139) (lf 1130496974353940492) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 7453232284685629177876) (lf 3391803) (lf 3391803))) (node (node (lf 963853893275631750) (lf 963856088875843612) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1597507) (lf 128657491050586) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 1130507971886301232) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359103) (lf 7674593222366639472676) (lf 3359103) (lf 3359103))) (node (node (lf 6509797401) (lf 92367433039912) (lf 6509797401) (lf 6509797401)) (node (lf 1663051) (lf 112158642372680) (lf 1663051) (lf 1663051)) (node (lf 630829) (lf 6125057697579801018376) (lf 630829) (lf 630829)) (node (lf 1106046) (lf 8560181056392919564330) (lf 1106046) (lf 1106046)))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (node (lf 7181131819) (lf 1008900882987483180) (lf 7181131819) (lf 7181131819)) (node (lf 1761367) (lf 1053962166686482522) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 7231799293808627335180) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 8855193845887406506012) (lf 1543675923) (lf 1543675923)) (node (lf 3557187621) (lf 12885491776) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956382669815962) (lf 1130507970141470742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342667) (lf 8560226080294565445652) (lf 3342667) (lf 3342667))) (node (node (lf 5972893705) (lf 1080949680932519964) (lf 5972893705) (lf 5972893705)) (node (lf 46734412161093) (lf 15704506474) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1130514570432561222) (lf 131407277777063) (lf 131407277777063)) (node (lf 918817895927611416) (lf 7969930278730879074340) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 15235113123) (lf 8265123222106065813544) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 1053965465221333064) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 7453232278088559411208) (lf 1974385) (lf 1974385)) (node (lf 1080976069815566412) (lf 8191291214212866113584) (lf 1080976069815566412) (lf 1080976069815566412)))) (node (node (node (lf 40134926082057) (lf 864774696171208728) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441649815) (lf 8855491120846208843872) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277079) (lf 7453232280287582666764) (lf 3277079) (lf 3277079))) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (node (lf 171528109228056) (lf 819272) (lf 171528109228056) (lf 171528109228056)) (node (lf 69825364451415) (lf 1130525562596212762) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490135) (lf 7674728322658879438870) (lf 3490135) (lf 3490135))) (node (node (lf 1270064576834265106) (lf 8855247895680004816936) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1468229558448218178) (lf 8855473085556978401338) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 62129454243913) (lf 7231754255613330292744) (lf 62129454243913) (lf 62129454243913)) (node (lf 963862688294420520) (lf 7969849215037097885734) (lf 963862688294420520) (lf 963862688294420520))) (node (node (lf 810742502202319010) (lf 98967589650476) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 990904631520952460) (lf 1053954470105088076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1085498367650955440) (lf 8560081958509419560968) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 119855828156506) (lf 8191327250706466537534) (lf 119855828156506) (lf 119855828156506))))) (node (node (node (node (lf 548899) (lf 8486204919017992585240) (lf 8781587036667273412678) (lf 548899)) (node (lf 26940786647049) (lf 954857684640268332) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 1035944470984310868) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 8781541966586139164680) (lf 7986798679) (lf 7986798679))) (node (node (lf 1207006483456303108) (lf 8265105198911463276568) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 35737416605737) (lf 8855392017465150701620) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332377) (lf 1130511267736879112) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 8560226075896518934540) (lf 3195179) (lf 3195179))) (node (node (lf 7822122132367603810436) (lf 8633941003393546321948) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105565935583390) (lf 131955623329876) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958095056) (lf 1130531060959739942) (lf 123709958095056) (lf 123709958095056)) (node (lf 3285391) (lf 7305793443383040573466) (lf 3285391) (lf 3285391))) (node (node (lf 120956816408724) (lf 7896071247040891846696) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535120437257) (lf 1053947873035321408) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126030764498567338) (lf 7674521149379438624776) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 13691314252) (lf 8560226090190170095654) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1597603) (lf 774702703623634968) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 8265105209906579554348) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510599237843) (lf 117656200708182) (lf 121510599237843) (lf 121510599237843)) (node (lf 1720444884563640414) (lf 6272559594774731063308) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302673) (lf 8634112137980363456536) (lf 1302673) (lf 1302673)) (node (lf 1080969475564863656) (lf 1080962875072053300) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1558295504352788506) (lf 1130525561656688652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))) (node (node (lf 1677910037) (lf 1008892085149630492) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 126458870415456) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1130525564072607792) (lf 1892455) (lf 1892455)) (node (lf 3473791) (lf 8781397866791225835556) (lf 3473791) (lf 3473791))) (node (node (lf 158336117080088) (lf 8855355982071061905448) (lf 158336117080088) (lf 158336117080088)) (node (lf 1486246157188956235) (lf 1053958868151468104) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7584211051) (lf 7305649318299359805448) (lf 7584211051) (lf 7584211051)) (node (lf 102263642112058) (lf 8191264189316566958122) (lf 102263642112058) (lf 102263642112058)))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022243) (lf 94566456524844) (lf 129205167022243) (lf 129205167022243)) (node (lf 47834326425623) (lf 8855473103149164445786) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 7010456379322219577356) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 7895981168451274506268) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 119859653066816) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853149) (lf 1130525562327777302) (lf 14832853149) (lf 14832853149)) (node (lf 3293521) (lf 8781695095570539806740) (lf 3293521) (lf 3293521))) (node (node (lf 119307280490633) (lf 7822194198753371848744) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681079912863791333380) (lf 864793391492759610) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 1130534361642156102) (lf 131407143526567) (lf 131407143526567)) (node (lf 1008889888475185176) (lf 7453250308979743342630) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 55528357437477) (lf 8634085125178692206632) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 131948912345160) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 8560036922513145774088) (lf 62129856716849) (lf 62129856716849)) (node (lf 116557293060180) (lf 7305793463174249873470) (lf 116557293060180) (lf 116557293060180)))) (node (node (node (lf 1188989886728962057) (lf 963853888912949272) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 96768634470564) (lf 126455917625396) (lf 96768634470564) (lf 96768634470564)) (node (lf 122609976533143) (lf 1080990361923141732) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195163) (lf 8560036924712169029644) (lf 3195163) (lf 3195163))) (node (node (lf 83418980840614172431630340) (lf 117658213859356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1414164371814629418) (lf 1032264) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099679) (lf 1130500274499485732) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490139) (lf 8191246163922941165590) (lf 3490139) (lf 3490139))) (node (node (lf 6862900449933387776138) (lf 11274879016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117661100425350) (lf 918839882200711232) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129453998121) (lf 5534689829625983565832) (lf 62129453998121) (lf 62129453998121)) (node (lf 1035920282600914984) (lf 7453367402570055188518) (lf 1035920282600914984) (lf 1035920282600914984))) (node (node (lf 810742502202318980) (lf 8633886968994110799916) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 62127843418185) (lf 8043744303011894837332) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 7674701293364533772296) (lf 679987) (lf 679987)) (node (lf 123154363039840) (lf 8191246189211708604484) (lf 123154363039840) (lf 123154363039840))))) (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 8560289158177139441734) (lf 1204357)) (node (lf 3288670217) (lf 94566456295468) (lf 3288670217) (lf 3288670217)) (node (lf 14698602707) (lf 8486484176279750525014) (lf 14698602707) (lf 14698602707)) (node (lf 16577798361) (lf 8191291192222633558024) (lf 16577798361) (lf 16577798361))) (node (node (lf 112710479126669) (lf 981868288362102808) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161333661736) (lf 8634058110177997701172) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101272279) (lf 1130522262853320712) (lf 15101272279) (lf 15101272279)) (node (lf 3506485) (lf 6125012668180596998164) (lf 3506485) (lf 3506485))) (node (node (lf 7822230220957885309060) (lf 1008892084880998428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 532543) (lf 14362116182) (lf 532543) (lf 532543)) (node (lf 6913040483) (lf 1130511270018580522) (lf 6913040483) (lf 6913040483)) (node (lf 3424627) (lf 8560181047596826542106) (lf 3424627) (lf 3424627))) (node (node (lf 10671579287) (lf 864783495888109608) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 954875276826345544) (lf 57730333810761) (lf 57730333810761)) (node (lf 876645) (lf 6051225685288554807304) (lf 876645) (lf 876645)) (node (lf 15033491552) (lf 8781695105466144456742) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1409359877) (lf 774702705502683160) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 963864886713696300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510599237781) (lf 1053959969005453398) (lf 121510599237781) (lf 121510599237781)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 7084306414808068325404) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 116560715481146) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 1130496974890811412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227975) (lf 8560172037099036901396) (lf 3227975) (lf 3227975))) (node (node (lf 1677910025) (lf 1035913683048103964) (lf 1677910025) (lf 1677910025)) (node (lf 13624729795) (lf 15435874404) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1130514569895690302) (lf 57731273252903) (lf 57731273252903)) (node (lf 702645114081869848) (lf 7969849213937586257956) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 11208532131) (lf 8486457129393218813992) (lf 11208532131) (lf 11208532131)) (node (lf 129207314784459) (lf 1008923970718318664) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523735147) (lf 8191093033839028895752) (lf 8523735147) (lf 8523735147)) (node (lf 123154362794056) (lf 7305766433879904206896) (lf 123154362794056) (lf 123154362794056)))) (node (node (node (lf 11074183301) (lf 10201366552) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 8855491092258906521644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038939215151126) (lf 1080983765792981082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178773) (lf 7969687071156861091852) (lf 3178773) (lf 3178773))) (node (node (lf 10403111059) (lf 8633850931400998748188) (lf 10403111059) (lf 10403111059)) (node (lf 12148048020) (lf 128655746220096) (lf 12148048020) (lf 12148048020)) (node (lf 14832804045) (lf 1130494776270176282) (lf 14832804045) (lf 14832804045)) (node (lf 3424597) (lf 7453232285785140805654) (lf 3424597) (lf 3424597))) (node (node (lf 118757524668552) (lf 8486276985408123666472) (lf 118757524668552) (lf 118757524668552)) (node (lf 112163408068740) (lf 8043744288718243676218) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870068535266394310) (lf 1130531063778312272) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 83571944439832) (lf 7305703377987562766374) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 88255274378863047984037892) (lf 1053934678895788072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793849485) (lf 126452293746760) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488242360368) (lf 7453250292487068925960) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 1008923973335646294) (lf 8560172060188781084734) (lf 1008923973335646294) (lf 1008923973335646294)))) (node (node (node (lf 92919001391241) (lf 1053925882802536472) (lf 92919001391241) (lf 92919001391241)) (node (lf 401451) (lf 864790091213045812) (lf 401451) (lf 401451)) (node (lf 9076798002144061571222) (lf 131949851967588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3440925) (lf 7305766414088694906892) (lf 3440925) (lf 3440925))) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911276699) (lf 123158993305676) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269340830) (lf 1130514568150859812) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375457) (lf 8191291199919214952470) (lf 3375457) (lf 3375457))) (node (node (lf 8043618172539877081226) (lf 119858042454056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 44535120453701) (lf 1053947873035092032) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404841) (lf 7305577260705321746440) (lf 132506789404841) (lf 132506789404841)) (node (lf 954857688062918700) (lf 7453376409769309945894) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 1035920284480454790) (lf 116559775957036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1513271052884082760) (lf 8265123246295321624660) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2023635) (lf 7305793433487435923464) (lf 2023635) (lf 2023635)) (node (lf 131950724382820) (lf 8560199085085080240196) (lf 131950724382820) (lf 131950724382820))))) (node (node (node (node (lf 1204359) (lf 7895963151853741735960) (lf 8191327257303536304202) (lf 1204359)) (node (lf 97318121824421) (lf 8633995055385167888428) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698569875) (lf 1008923970986836054) (lf 14698569875) (lf 14698569875)) (node (lf 16510681304) (lf 8560262102494514708488) (lf 16510681304) (lf 16510681304))) (node (node (lf 112711552835717) (lf 1008889886126374936) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 1053941275965554740) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622493337) (lf 1130484879725854732) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227961) (lf 7674539170375017906196) (lf 3227961) (lf 3227961))) (node (node (lf 152837887819799) (lf 8633995046589074866204) (lf 152837887819799) (lf 152837887819799)) (node (lf 12953567408) (lf 14362329174) (lf 12953567408) (lf 12953567408)) (node (lf 15504007331) (lf 1130522265135022122) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 6494001601647080685604) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 981877083783888936) (lf 14966579351) (lf 14966579351)) (node (lf 99135754527527676485877828) (lf 112156897542216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 925773) (lf 7674539163777948139528) (lf 925773) (lf 925773)) (node (lf 15436177510) (lf 8781505956480817807402) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 2483134469) (lf 810731500642664472) (lf 2483134469) (lf 2483134469)) (node (lf 3959791659) (lf 981879285223211052) (lf 3959791659) (lf 3959791659)) (node (lf 990910679573217428) (lf 8634085152666482901082) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 14026940553) (lf 8043537106642709839900) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 12483067962) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675210) (lf 1130493676490096662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408201) (lf 8191246162823429537812) (lf 3408201) (lf 3408201))) (node (node (lf 5972893717) (lf 8634112140179386712092) (lf 5972893717) (lf 5972893717)) (node (lf 15235375299) (lf 128658296356966) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 1130531062570352702) (lf 128108608643271) (lf 128108608643271)) (node (lf 10201653272) (lf 7674737337554715590692) (lf 10201653272) (lf 10201653272))) (node (node (lf 11476983971) (lf 963862685945610280) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173263995018) (lf 1008926169741606984) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 131957436268774) (lf 6494001586253917896712) (lf 131957436268774) (lf 131957436268774)) (node (lf 131950455947336) (lf 7305793455477668479024) (lf 131950455947336) (lf 131950455947336)))) (node (node (node (lf 1237127) (lf 10201579544) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748119) (lf 123153758847072) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293461) (lf 7305649320498383061004) (lf 3293461) (lf 3293461))) (node (node (lf 14161240211) (lf 8486313007608072929308) (lf 14161240211) (lf 14161240211)) (node (lf 4362412057) (lf 14227767368) (lf 4362412057) (lf 4362412057)) (node (lf 1826911) (lf 1130512368456482842) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 7010555464011580047382) (lf 3359063) (lf 3359063))) (node (node (lf 50031738724379) (lf 7527082322370501181480) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 8634058113476532584506) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 5534653800828964536328) (lf 1908841) (lf 1908841)) (node (lf 11275395112) (lf 8560081975002093977638) (lf 11275395112) (lf 11275395112))) (node (node (lf 99517413531813) (lf 8855473075661373751336) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793800333) (lf 954875277900152908) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789224625) (lf 8781415865796572561416) (lf 132506789224625) (lf 132506789224625)) (node (lf 117656804900950) (lf 8560181067388035842110) (lf 117656804900950) (lf 117656804900950)))) (node (node (node (lf 756688309476966532) (lf 8633995044390051610648) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 352295) (lf 954862082686779444) (lf 352295) (lf 352295)) (node (lf 1777753) (lf 1130484879457419272) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 7453367388276404027404) (lf 3277089) (lf 3277089))) (node (node (lf 117108525703317) (lf 7822257242551085383708) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126002723126591642) (lf 131955086458956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338129) (lf 1130496976098770982) (lf 6510338129) (lf 6510338129)) (node (lf 3514795) (lf 8781650060673777647638) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 128654135607336) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852103) (lf 8855401031261475225664) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 8191020976244990836744) (lf 1925227) (lf 1925227)) (node (lf 12080701492) (lf 8560181054193896308774) (lf 12080701492) (lf 12080701492))) (node (node (lf 2751782949) (lf 11543543852) (lf 2751782949) (lf 2751782949)) (node (lf 132505178579089) (lf 8486511196778003169364) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056371) (lf 8191237149027105013768) (lf 2056371) (lf 2056371)) (node (lf 128652189614186) (lf 8191327254005001420868) (lf 128652189614186) (lf 128652189614186)))))) (node (node (node (node (node (lf 286725) (lf 702645109585575960) (lf 7969930297422576746566) (lf 286725)) (node (lf 7046766631) (lf 7084387488397454164012) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 116556689080404) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7969885227341442498568) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 8855392002071987912728) (lf 1663115) (lf 1663115)) (node (lf 909375) (lf 8486421107193269551156) (lf 909375) (lf 909375)) (node (lf 53332287348761) (lf 1130496974085505032) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260711) (lf 7674737324360576057356) (lf 3260711) (lf 3260711))) (node (node (lf 117110136348821) (lf 8265006121918684200988) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405471) (lf 14227898452) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890961617) (lf 1130514568285077542) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457383) (lf 7969741122048971030554) (lf 3457383) (lf 3457383))) (node (node (lf 121506572230797) (lf 864783492264230952) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 8634085138372831739968) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207851638955) (lf 7010438362724686807048) (lf 129207851638955) (lf 129207851638955)) (node (lf 12886040640) (lf 8781559997477323096102) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 1597579) (lf 756688308737998872) (lf 8781650096957661364312) (lf 1597579)) (node (lf 128104447402121) (lf 8855392013067104190508) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544182333624451366932) (lf 1035945568885309526) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056413) (lf 5682263784414951669772) (lf 2056413) (lf 2056413))) (node (node (lf 7527046286980775231620) (lf 1053925882802765848) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030800529) (lf 1035926878798266420) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440955) (lf 7453250299084138692628) (lf 3440955) (lf 3440955))) (node (node (lf 963857191877664902) (lf 8634040082585348653084) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4765294659) (lf 131956025983066) (lf 4765294659) (lf 4765294659)) (node (lf 6778806341) (lf 1130512369932877872) (lf 6778806341) (lf 6778806341)) (node (lf 3383707) (lf 7969741127546529169444) (lf 3383707) (lf 3383707))) (node (node (lf 6510092317) (lf 7822338313941447966760) (lf 6510092317) (lf 6510092317)) (node (lf 58829979623499) (lf 963886874261880904) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 6272631650169745866760) (lf 1957999) (lf 1957999)) (node (lf 1138814) (lf 8781541985277836836906) (lf 1138814) (lf 1138814)))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380184383522) (lf 1035922479141126188) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 52232775721031) (lf 1080983764853358682) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7453160222693544607756) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 756690507761254428) (lf 1812111379) (lf 1812111379)) (node (lf 3557187605) (lf 112163071557696) (lf 3557187605) (lf 3557187605)) (node (lf 15101305051) (lf 1130512368188047382) (lf 15101305051) (lf 15101305051)) (node (lf 3178833) (lf 8781587009179482718228) (lf 3178833) (lf 3178833))) (node (node (lf 84122774184073) (lf 6641602578033813061672) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505183301) (lf 16107159664) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 1130517868967493702) (lf 135805324288199) (lf 135805324288199)) (node (lf 954846692946640920) (lf 8191291207615796346916) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 8338730055520019054755) (lf 8634058103580927934504) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 123153758814280) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 7674593206973476683784) (lf 7584211025) (lf 7584211025)) (node (lf 112159246762060) (lf 8560226095687728234544) (lf 112159246762060) (lf 112159246762060)))) (node (node (node (lf 1188972293469052932) (lf 864774698050256920) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 95119232770189) (lf 119858847760436) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415255) (lf 1053965466563592288) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293463) (lf 7674593209172499939340) (lf 3293463) (lf 3293463))) (node (node (lf 46732801155093) (lf 10469572636) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405158271601672216) (lf 15435874376) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 1576312652513886294) (lf 1130534358689366042) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3359067) (lf 8560172038198548529174) (lf 3359067) (lf 3359067))) (node (node (lf 120407194837147) (lf 810740300359565352) (lf 120407194837147) (lf 120407194837147)) (node (lf 1468229559387750471) (lf 1035930177333149754) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 57731273269289) (lf 7305541231908302716936) (lf 57731273269289) (lf 57731273269289)) (node (lf 1008898684568207400) (lf 8191210143922015158310) (lf 1008898684568207400) (lf 1008898684568207400))) (node (node (lf 774711505958748292) (lf 7822230229749414133804) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 990906280989720716) (lf 1080976068271964236) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132506722107568) (lf 8781442887394336833544) (lf 132506722107568) (lf 132506722107568)) (node (lf 123154362826848) (lf 8781650082664010203198) (lf 123154362826848) (lf 123154362826848))))) (node (node (node (node (lf 1161964990027153412) (lf 8633778871607937433624) (lf 8191327255104513048646) (lf 1161964990027153412)) (node (lf 2751766537) (lf 94564711465004) (lf 2751766537) (lf 2751766537)) (node (lf 14698586323) (lf 8855491114249139077204) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 7674755336560062316552) (lf 2023655) (lf 2023655))) (node (node (lf 1207006484530044932) (lf 963853889852588056) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 62125695672361) (lf 963869283015376948) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972287513) (lf 1130512367248523272) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178801) (lf 8191327223218675843084) (lf 3178801) (lf 3178801))) (node (node (lf 7822230220957885309074) (lf 954848888547246108) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12886466718) (lf 14228111444) (lf 12886466718) (lf 12886466718)) (node (lf 123709958062288) (lf 1130534359494672422) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457393) (lf 7674728324857902694426) (lf 3457393) (lf 3457393))) (node (node (lf 120956816408716) (lf 8265006128515753967656) (lf 120956816408716) (lf 120956816408716)) (node (lf 57730333745221) (lf 105561572802624) (lf 57730333745221) (lf 57730333745221)) (node (lf 1126029114627145898) (lf 7969669054559328321544) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 14228185172) (lf 8191327237512327004198) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 7158066364012550996100) (lf 7527046284777389129752) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 963864884968865836) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311307530389) (lf 8634112172065223917654) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563640382) (lf 6493920523659648335884) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302667) (lf 1080947481909264408) (lf 1302667) (lf 1302667)) (node (lf 1080961228892078224) (lf 105565599039546) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610379350171) (lf 1130534357749841932) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195205) (lf 7674728321559367811092) (lf 3195205) (lf 3195205))) (node (node (lf 1677910037) (lf 8486511165991677591580) (lf 1677910037) (lf 1677910037)) (node (lf 13624713411) (lf 128657893703776) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482311) (lf 1130534360165761072) (lf 57731273482311) (lf 57731273482311)) (node (lf 3506559) (lf 7453250307880231714852) (lf 3506559) (lf 3506559))) (node (node (lf 158336117375000) (lf 7896161319033439420456) (lf 158336117375000) (lf 158336117375000)) (node (lf 1486246157188948034) (lf 1080980466318344264) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 69826572574823) (lf 7453223270889304653832) (lf 69826572574823) (lf 69826572574823)) (node (lf 102263910547514) (lf 8560199070791429079082) (lf 102263910547514) (lf 102263910547514)))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 8634112148975479734316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232641372183) (lf 1035947769519194202) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7231817308207136849932) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 8043555121041219354652) (lf 10403094675) (lf 10403094675)) (node (lf 12148162724) (lf 123158187999296) (lf 12148162724) (lf 12148162724)) (node (lf 15101305045) (lf 1130531059885998102) (lf 15101305045) (lf 15101305045)) (node (lf 3342673) (lf 6125057705276382412822) (lf 3342673) (lf 3342673))) (node (node (lf 84122707067016) (lf 7895981175048344272936) (lf 84122707067016) (lf 84122707067016)) (node (lf 117111747289283) (lf 981886979388538938) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 1130517869235929162) (lf 135805726941383) (lf 135805726941383)) (node (lf 83571944226840) (lf 8191120071929467584550) (lf 83571944226840) (lf 83571944226840))) (node (node (lf 55528894308389) (lf 8855446054063609479208) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301387) (lf 8456536136) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584161873) (lf 8781397851398063046664) (lf 7584161873) (lf 7584161873)) (node (lf 1035944471588290644) (lf 7674728344649111994430) (lf 1035944471588290644) (lf 1035944471588290644)))) (node (node (node (lf 84122371432581) (lf 981868287690866712) (lf 84122371432581) (lf 84122371432581)) (node (lf 96768634470540) (lf 128654940913716) (lf 96768634470540) (lf 96768634470540)) (node (lf 135804653068439) (lf 126452293746788) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244315) (lf 7231889365801174908940) (lf 3244315) (lf 3244315))) (node (node (lf 86321931657363) (lf 119857237147676) (lf 86321931657363) (lf 86321931657363)) (node (lf 1414164371814629402) (lf 116561923440716) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373654) (lf 1130507971080994852) (lf 123160269373654) (lf 123160269373654)) (node (lf 3539291) (lf 8560181045397803286550) (lf 3539291) (lf 3539291))) (node (node (lf 8043492070650799079562) (lf 112161460944936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 126457193447558) (lf 954868679756546112) (lf 126457193447558) (lf 126457193447558)) (node (lf 108807456308923179341512744) (lf 6051198663690790535176) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 1053934681110429736) (lf 7674728331454972461094) (lf 1053934681110429736) (lf 1053934681110429736))) (node (node (lf 1324114368224616482) (lf 810742499382820908) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 7969849198544423469064) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126452897726564) (lf 8560181070686570725444) (lf 126452897726564) (lf 126452897726564))))) (node (node (node (node (lf 1335429) (lf 7084306412609045069848) (lf 8781650087062056714310) (lf 1335429)) (node (lf 7046832169) (lf 7896125292435443646508) (lf 7046832169) (lf 7046832169)) (node (lf 14430134467) (lf 8634058128869695373398) (lf 14430134467) (lf 14430134467)) (node (lf 16510681304) (lf 8560226073697495678984) (lf 16510681304) (lf 16510681304))) (node (node (lf 112711552868493) (lf 8486484142194890063896) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766697) (lf 1008905279289163828) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709622509721) (lf 1130525561388253192) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522869) (lf 7010456383720266088468) (lf 3522869) (lf 3522869))) (node (node (lf 1237015) (lf 85768618442780) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 126458199326806) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 1130512369530224682) (lf 7181492323) (lf 7181492323)) (node (lf 3473779) (lf 8560226083593100328986) (lf 3473779) (lf 3473779))) (node (node (lf 12819095707) (lf 918826688061177896) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 963882476215304264) (lf 48933703852041) (lf 48933703852041)) (node (lf 876621) (lf 6125012661583527231496) (lf 876621) (lf 876621)) (node (lf 1106020) (lf 7453277332776530870314) (lf 1106020) (lf 1106020)))) (node (node (node (lf 2483101701) (lf 8633850929201975492632) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915957384) (lf 8265123224305089069100) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119311307415701) (lf 1080981566769725526) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 7453151215494289850380) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 7527028272577902870556) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 117660227125306) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 1130507970007253012) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260743) (lf 8781532965983954173972) (lf 3260743) (lf 3260743))) (node (node (lf 5972893719) (lf 1053928081826021404) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 15704342628) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 1130517868430622782) (lf 61029808136231) (lf 61029808136231)) (node (lf 756688309341978648) (lf 7305793448880598712356) (lf 756688309341978648) (lf 756688309341978648))) (node (node (lf 11476967587) (lf 954855488435683368) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 1035945568885194824) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523735143) (lf 8560027915313891016712) (lf 8523735143) (lf 8523735143)) (node (lf 9060515912) (lf 7969849220534656024624) (lf 9060515912) (lf 9060515912)))) (node (node (node (lf 13221666949) (lf 126454038577176) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 1053936879261270060) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511405016791359471638) (lf 1035951066443448416) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195157) (lf 6125057699778824273932) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 4362510377) (lf 131954281152576) (lf 4362510377) (lf 4362510377)) (node (lf 14832803997) (lf 1130496975293464602) (lf 14832803997) (lf 14832803997)) (node (lf 3473749) (lf 8191102048734865047574) (lf 3473749) (lf 3473749))) (node (node (lf 1269787) (lf 8633850937998068514856) (lf 1269787) (lf 1269787)) (node (lf 116561454579844) (lf 8265105217603160948794) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266394278) (lf 1130531064717836382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 756690508633669660) (lf 7453277330577507614758) (lf 756690508633669660) (lf 756690508633669660))) (node (node (lf 88255274414891845003001860) (lf 1080956277062664232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301381) (lf 1080992560946430024) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192074449) (lf 7674611221371986198536) (lf 132507192074449) (lf 132507192074449)) (node (lf 117656804687958) (lf 7674737351848366751806) (lf 117656804687958) (lf 117656804687958)))) (node (node (node (lf 6198790635083801870468) (lf 1080947480969412632) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 401447) (lf 8486367063997741006900) (lf 401447) (lf 401447)) (node (lf 9076770979996205891734) (lf 1080990362862747750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178785) (lf 7969849200743446724620) (lf 3178785) (lf 3178785))) (node (node (lf 117110136283283) (lf 128653330300956) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 13691027532) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177982622) (lf 1130525563267301412) (lf 122610177982622) (lf 122610177982622)) (node (lf 3408225) (lf 8560226081394077073430) (lf 3408225) (lf 3408225))) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 918839883811356736) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257833) (lf 7453151213295266594824) (lf 15638257833) (lf 15638257833)) (node (lf 963864887317676076) (lf 7674737338654227218470) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 126455112851590) (lf 117659287601196) (lf 126455112851590) (lf 126455112851590)) (node (lf 1513271053890756680) (lf 981901273710936148) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603)) (node (lf 9060728932) (lf 7969930296323065118788) (lf 9060728932) (lf 9060728932))))) (node (node (node (node (lf 1335431) (lf 8264898033328603856920) (lf 8191327260602071187536) (lf 1335431)) (node (lf 92919941079177) (lf 8855355984270085161004) (lf 92919941079177) (lf 92919941079177)) (node (lf 8043744303020015894674) (lf 8486511197877514797142) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1900760) (lf 8560289124092278980616) (lf 1900760) (lf 1900760))) (node (node (lf 112711552966797) (lf 8486511163792654336024) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 1080962874132430900) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368537) (lf 1130488178260787212) (lf 14564368537) (lf 14564368537)) (node (lf 3277113) (lf 7969687075554907602964) (lf 3277113) (lf 3277113))) (node (node (lf 118208171548823) (lf 954848889621086236) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581246) (lf 123159932829786) (lf 1581246) (lf 1581246)) (node (lf 15772442819) (lf 1130525563669954602) (lf 15772442819) (lf 15772442819)) (node (lf 3187075) (lf 7231871364596804927524) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 1008898681950765096) (lf 14966841503) (lf 14966841503)) (node (lf 99135164195684672269221896) (lf 1035940071326974024) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 925741) (lf 7969687068957837836296) (lf 925741) (lf 925741)) (node (lf 15704580202) (lf 7453367404769078444074) (lf 15704580202) (lf 15704580202)))) (node (node (node (lf 4630618117) (lf 7527082313574408159256) (lf 4630618117) (lf 4630618117)) (node (lf 7181017131) (lf 1008900881242652716) (lf 7181017131) (lf 7181017131)) (node (lf 972894631594852500) (lf 8855446081551400173658) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3482023) (lf 8559955859918876213260) (lf 3482023) (lf 3482023))) (node (node (lf 14027202705) (lf 8264898035527627112476) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675162) (lf 1130494776001740822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457353) (lf 8560181044298291658772) (lf 3457353) (lf 3457353))) (node (node (lf 204809) (lf 8855473069064303984668) (lf 204809) (lf 204809)) (node (lf 8338874188302428700867) (lf 131956831289446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643239) (lf 1130534361105285182) (lf 128108608643239) (lf 128108608643239)) (node (lf 10201686040) (lf 7969885242734605287460) (lf 10201686040) (lf 10201686040))) (node (node (lf 12013854883) (lf 8634040089182418419752) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 119855223881800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16108085482) (lf 7010510420318724866056) (lf 16108085482) (lf 16108085482)) (node (lf 9060728904) (lf 7969876242132420296752) (lf 9060728904) (lf 9060728904)))) (node (node (node (lf 1368199) (lf 7822257240352062128152) (lf 1368199) (lf 1368199)) (node (lf 3020251149) (lf 12080185396) (lf 3020251149) (lf 3020251149)) (node (lf 122610110881991) (lf 8634112177562782056544) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162391) (lf 8191093036038052151308) (lf 3162391) (lf 3162391))) (node (node (lf 7748434236364146507923) (lf 8633886960198017777692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405158271601672216) (lf 14362001480) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 53332690034775) (lf 1130514567479771162) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408215) (lf 7969849206241004863510) (lf 3408215) (lf 3408215))) (node (node (lf 50031738707987) (lf 7822230227550390878248) (lf 50031738707987) (lf 50031738707987)) (node (lf 56630687899719) (lf 981886981804605498) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 5682227753418909384712) (lf 62129454243941) (lf 62129454243941)) (node (lf 864783496492089384) (lf 7231979452087373643814) (lf 864783496492089384) (lf 864783496492089384))) (node (node (lf 99517145063557) (lf 1035920281728499752) (lf 99517145063557) (lf 99517145063557)) (node (lf 990906280989769924) (lf 8855392030659290234956) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507124957392) (lf 7231916385199915925512) (lf 132507124957392) (lf 132507124957392)) (node (lf 1035947770123173978) (lf 7969930293024530235454) (lf 1035947770123173978) (lf 1035947770123173978)))) (node (node (node (lf 756688309946753158) (lf 8855355973274968883224) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 516139) (lf 98962757976116) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 1130485978969063432) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326241) (lf 7674728317161321299980) (lf 3326241) (lf 3326241))) (node (node (lf 99516071190661) (lf 8043618171436002656284) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 13691240524) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1130500274633703462) (lf 6510288977) (lf 6510288977)) (node (lf 3375461) (lf 6125057707475405668378) (lf 3375461) (lf 3375461))) (node (node (lf 1946329101) (lf 131952670539816) (lf 1946329101) (lf 1946329101)) (node (lf 57729796874311) (lf 981890278594658368) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 6051207670890045292552) (lf 7181262891) (lf 7181262891)) (node (lf 98965106786356) (lf 7674755353052736733222) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 22542605918217) (lf 126455380754476) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429430988) (lf 8634085149367948017748) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859795) (lf 8560172030501967134728) (lf 1859795) (lf 1859795)) (node (lf 6198808653873847435288) (lf 8560262135479863541828) (lf 6198808653873847435288) (lf 6198808653873847435288)))))) (node (node (node (node (node (lf 548869) (lf 7526974227183351070744) (lf 8191291226307494019142) (lf 548869)) (node (lf 57727112241161) (lf 8043618180232095678508) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 8634112170965712289876) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 8191246156226359771144) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 954846692342661144) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 8855355988668131672116) (lf 1450033) (lf 1450033)) (node (lf 48934106505241) (lf 1130500272620437512) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309863) (lf 8560181039900245147660) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283269) (lf 864776897073512476) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935583390) (lf 126458065109076) (lf 105565935583390) (lf 105565935583390)) (node (lf 1013431976714764496) (lf 1130517866820010022) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3228009) (lf 7453250302382673575962) (lf 3228009) (lf 3228009))) (node (node (lf 121506572181645) (lf 7527136365566029725736) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852101) (lf 8855446067257749012544) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498763978) (lf 7231799291609604079624) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 1105992) (lf 7969930279830390702118) (lf 1105992) (lf 1105992)))) (node (node (node (lf 1335443) (lf 6641602569237720039448) (lf 8781695136252470034526) (lf 1335443)) (node (lf 97318121808009) (lf 954857687458938924) (lf 97318121808009) (lf 97318121808009)) (node (lf 1531270608053633044) (lf 1053959967663226966) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2048220) (lf 6051198665889813790732) (lf 2048220) (lf 2048220))) (node (node (lf 1187979) (lf 1080947480969642008) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 8855491096656953032756) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 1130507969470382092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522875) (lf 7969786154746709934100) (lf 3522875) (lf 3522875))) (node (node (lf 963857191810515078) (lf 8855401011470265925660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 14630764634) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1130514568956166192) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408255) (lf 8191102056431446442020) (lf 3408255) (lf 3408255))) (node (node (lf 6510092313) (lf 8265060171711282511912) (lf 6510092313) (lf 6510092313)) (node (lf 1486237360156401730) (lf 1008922871206674504) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 62129856929895) (lf 6493992579054663139336) (lf 62129856929895) (lf 62129856929895)) (node (lf 981886982677020730) (lf 7674755355251759988778) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 10000343173) (lf 10201137176) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 1053936877919043628) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232775720983) (lf 119855223963738) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7674521151578461880332) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 6641602571436743295004) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 116561118134336) (lf 3557072917) (lf 3557072917)) (node (lf 14832853205) (lf 1130514567211335702) (lf 14832853205) (lf 14832853205)) (node (lf 3211601) (lf 8191327227616722354196) (lf 3211601) (lf 3211601))) (node (node (lf 119307280507029) (lf 94569274638376) (lf 119307280507029) (lf 119307280507029)) (node (lf 55531042054213) (lf 8043645209526441345082) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 1130525565549002822) (lf 128108608413863) (lf 128108608413863)) (node (lf 963853892201398296) (lf 8191327236412815376420) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 1351717) (lf 1008898682219397160) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 126450683117640) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 7969741112153366380552) (lf 7584210993) (lf 7584210993)) (node (lf 963886877550231636) (lf 8560289146082511536176) (lf 963886877550231636) (lf 963886877550231636)))) (node (node (node (lf 1188989885655097348) (lf 918817891968155672) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 1080987064327864416) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 7969741114352389636108) (lf 3326231) (lf 3326231))) (node (node (lf 46732801187861) (lf 112160655638556) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 15704342600) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 1130494776941264932) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391835) (lf 8781532967083465801750) (lf 3391835) (lf 3391835))) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468229559387742274) (lf 8855491099955487916090) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 62129454227529) (lf 7453115184498247565320) (lf 62129454227529) (lf 62129454227529)) (node (lf 92368037249064) (lf 8560145025396877279270) (lf 92368037249064) (lf 92368037249064))) (node (node (lf 810740302977712260) (lf 8264952087519248678956) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1712209) (lf 8855473095452583051340) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7231979435594699227144) (lf 974899) (lf 974899)) (node (lf 1035951068658057312) (lf 7674737355146901635140) (lf 1035951068658057312) (lf 1035951068658057312))))) (node (node (node (node (lf 1106053) (lf 8855139800492854706200) (lf 8560262136579375169606) (lf 1106053)) (node (lf 7046766629) (lf 1053936877918814252) (lf 7046766629) (lf 7046766629)) (node (lf 14295916739) (lf 1080980467258097748) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 8560199052099731406856) (lf 2023639) (lf 2023639))) (node (node (lf 1207006484530167821) (lf 963853891597418520) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 62126769446957) (lf 8855401024664405458996) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287234073) (lf 1130514566271811592) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309873) (lf 7010438369321756573716) (lf 3309873) (lf 3309873))) (node (node (lf 7822230218758660702340) (lf 963856087936204828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819316894) (lf 119861129461846) (lf 12819316894) (lf 12819316894)) (node (lf 123709823844560) (lf 1130500274902138922) (lf 123709823844560) (lf 123709823844560)) (node (lf 3482023) (lf 8560172040397571784730) (lf 3482023) (lf 3482023))) (node (node (lf 990878240020267148) (lf 864783494143279144) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166948361) (lf 1053947874377547840) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444022773874507946) (lf 8191029983444245594120) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 14228217940) (lf 8560289140584953397286) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1089541) (lf 7822194189957278826520) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 8634040091381441675308) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121510330785989) (lf 1035945570495938646) (lf 121510330785989) (lf 121510330785989)) (node (lf 1720444884563509310) (lf 7010429357724455305228) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302663) (lf 6641584557038233780252) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 12482838586) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510733439179) (lf 1130488178797658132) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162439) (lf 7969876226739257507860) (lf 3162439) (lf 3162439))) (node (node (lf 1677910025) (lf 8634085118581622439964) (lf 1677910025) (lf 1677910025)) (node (lf 14161584323) (lf 131956428636256) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 1130511271360757822) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539327) (lf 8560081973902582349860) (lf 3539327) (lf 3539327))) (node (node (lf 2617548835) (lf 8043735271623384268840) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 116556688949320) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523751535) (lf 7674584199774221926408) (lf 8523751535) (lf 8523751535)) (node (lf 117656804573256) (lf 8781559999676346351658) (lf 117656804573256) (lf 117656804573256)))) (node (node (node (lf 11074117765) (lf 119856968712216) (lf 11074117765) (lf 11074117765)) (node (lf 1053936882281627786) (lf 8855473077860397006892) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 65426780905495) (lf 8855491117547673960538) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 7305604284502109274124) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 774704904525938716) (lf 12013707411) (lf 12013707411)) (node (lf 12148162708) (lf 12885721152) (lf 12148162708) (lf 12148162708)) (node (lf 15101305037) (lf 1130534358420930582) (lf 15101305037) (lf 15101305037)) (node (lf 3375445) (lf 7231871356900223533078) (lf 3375445) (lf 3375445))) (node (node (lf 118757524684948) (lf 8264916056523206393896) (lf 118757524684948) (lf 118757524684948)) (node (lf 117111747289221) (lf 1008908577555415098) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 1130525565817438282) (lf 135805726941351) (lf 135805726941351)) (node (lf 1035911486239457304) (lf 8560054953404329705510) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 55528894341157) (lf 1008898683964227624) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 1053968763756265544) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583965233) (lf 7231889363602151653384) (lf 7583965233) (lf 7583965233)) (node (lf 1080980467862077524) (lf 7969876249829001691198) (lf 1080980467862077524) (lf 1080980467862077524)))) (node (node (node (lf 92918464454789) (lf 1008889885857742872) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119165653132) (lf 131953475846196) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798002144061571270) (lf 1080992560946430052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277083) (lf 7453250294686092181516) (lf 3277083) (lf 3277083))) (node (node (lf 99516071190675) (lf 123155772080156) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414162721943142426) (lf 117661435084876) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973726) (lf 1130511269615927332) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3318163) (lf 8781541974282720559126) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 116559507521576) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 126458200121478) (lf 963875879145504832) (lf 126458200121478) (lf 126458200121478)) (node (lf 13282160193960214593576) (lf 7010429355525432049672) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 1080956278606266408) (lf 7969876236634862157862) (lf 1080956278606266408) (lf 1080956278606266408))) (node (node (lf 127004935774371) (lf 11543314476) (lf 127004935774371) (lf 127004935774371)) (node (lf 62128917192777) (lf 8634040113371674230868) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 8191210127429340741640) (lf 2056439) (lf 2056439)) (node (lf 128652189450340) (lf 8781541999571487998020) (lf 128652189450340) (lf 128652189450340))))) (node (node (node (node (lf 1597573) (lf 756688305114120216) (lf 8781695123058330501190) (lf 1597573)) (node (lf 57727649128457) (lf 918828888695078956) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 8855419057754612645974) (lf 14430134419) (lf 14430134419)) (node (lf 2015464) (lf 8781587002582412951560) (lf 2015464) (lf 2015464))) (node (node (lf 95118293049477) (lf 8855419023669752184856) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390276241) (lf 8634085131775761973300) (lf 97318390276241) (lf 97318390276241)) (node (lf 14564384921) (lf 1130531058946473992) (lf 14564384921) (lf 14564384921)) (node (lf 3178809) (lf 7231817312605183361044) (lf 3178809) (lf 3178809))) (node (node (lf 152833727062034) (lf 1035913683047874588) (lf 152833727062034) (lf 152833727062034)) (node (lf 532529) (lf 128657222615126) (lf 532529) (lf 532529)) (node (lf 15772475619) (lf 1130514568553513002) (lf 15772475619) (lf 15772475619)) (node (lf 3506547) (lf 8191327230915257237530) (lf 3506547) (lf 3506547))) (node (node (lf 14966579355) (lf 954855485617012776) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 981896874993221704) (lf 57729796874249) (lf 57729796874249)) (node (lf 876589) (lf 6272586614173472079880) (lf 876589) (lf 876589)) (node (lf 1138788) (lf 7453340383171314171946) (lf 1138788) (lf 1138788)))) (node (node (node (lf 4630585349) (lf 8855211858086892765208) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915941000) (lf 981879283478380588) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 121510330671253) (lf 1008926170010091610) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 7674512144379207122956) (lf 3219847) (lf 3219847))) (node (node (lf 14026940557) (lf 7822176177757792567324) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 1130534358286712852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 7674737328758622568468) (lf 3293511) (lf 3293511))) (node (node (lf 204821) (lf 1080949679992897564) (lf 204821) (lf 204821)) (node (lf 15235342531) (lf 16107044964) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 1130522266477199422) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 774702707851493400) (lf 7674728330355460833316) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 12013838499) (lf 8043744278822639026216) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 1053959967663112264) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192090855) (lf 8781388844198808289288) (lf 132507192090855) (lf 132507192090855)) (node (lf 126452897726536) (lf 8191210149419573297200) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 13221798021) (lf 128653061865496) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1080958477025542188) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215052822) (lf 1053965465221365856) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227925) (lf 6272631652368769122316) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 810733699665920028) (lf 14161207443) (lf 14161207443)) (node (lf 4362510361) (lf 12885934144) (lf 4362510361) (lf 4362510361)) (node (lf 14832738461) (lf 1130500273828397082) (lf 14832738461) (lf 14832738461)) (node (lf 3490133) (lf 8560036930209727168534) (lf 3490133) (lf 3490133))) (node (node (lf 32437539397651) (lf 774711503340535848) (lf 32437539397651) (lf 32437539397651)) (node (lf 954875284410613892) (lf 8855401027962940342330) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076843046387410583718) (lf 1130534363252768862) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 810733703893778460) (lf 7969786164642314584102) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 99517145063587) (lf 92367433269288) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724033677) (lf 128651317035080) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074417) (lf 7969759126551875895304) (lf 132507192074417) (lf 132507192074417)) (node (lf 1035945571099918422) (lf 7969885257028256448574) (lf 1035945571099918422) (lf 1035945571099918422)))) (node (node (node (lf 684626317392527492) (lf 8265060162915189489688) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 516145) (lf 8633941016587685855284) (lf 516145) (lf 516145)) (node (lf 9076798002144061472918) (lf 1080992561886003306) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211553) (lf 8191210129628363997196) (lf 3211553) (lf 3211553))) (node (node (lf 86321931657349) (lf 131951865233436) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126004372998078634) (lf 126457528238156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 1130531060825522212) (lf 1843297) (lf 1843297)) (node (lf 3440993) (lf 8191327228716233981974) (lf 3440993) (lf 3440993))) (node (node (lf 1946378261) (lf 11275108392) (lf 1946378261) (lf 1946378261)) (node (lf 57729259987013) (lf 8855355995265201438784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145129) (lf 7674512142180183867400) (lf 16175145129) (lf 16175145129)) (node (lf 1035922481355735084) (lf 7969885243834116915238) (lf 1035922481355735084) (lf 1035922481355735084))) (node (node (lf 126455045701766) (lf 119858310889516) (lf 126455045701766) (lf 126455045701766)) (node (lf 132506252353741) (lf 8855419056655101018196) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056419) (lf 7674728314962298044424) (lf 2056419) (lf 2056419)) (node (lf 1080990363466727526) (lf 8191291225207982391364) (lf 1080990363466727526) (lf 1080990363466727526))))) (node (node (node (node (lf 1597575) (lf 756688306993168408) (lf 8560262142076933308496) (lf 1597575)) (node (lf 128104447402149) (lf 7896161321232462676012) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933972254741) (lf 8634085150467459645526) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056427) (lf 8781650052977196253192) (lf 2056427) (lf 2056427))) (node (node (lf 6346382602072256233604) (lf 8855446045267516456984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 98964503035956) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272217) (lf 1130493675819008012) (lf 15101272217) (lf 15101272217)) (node (lf 3309881) (lf 7231862348601457147924) (lf 3309881) (lf 3309881))) (node (node (lf 711652314142883974) (lf 8855392004271011168284) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953567408) (lf 14630551642) (lf 12953567408) (lf 12953567408)) (node (lf 15772442787) (lf 1130531061228175402) (lf 15772442787) (lf 15772442787)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552459926) (lf 92365688209448) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99135754527523827993837576) (lf 1053954470104891464) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 827469) (lf 8191047997842755108872) (lf 827469) (lf 827469)) (node (lf 16107233392) (lf 8560172049193664806954) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 2483200005) (lf 810731502521712664) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 8634085127377715462188) (lf 58827831877675) (lf 58827831877675)) (node (lf 990909030104334484) (lf 1008926171754922074) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761))) (node (node (lf 936845489248239752) (lf 756690506016423964) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12550824083) (lf 128655343566906) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029609626) (lf 1130496975025029142) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162443) (lf 7674755343157132083220) (lf 3162443) (lf 3162443))) (node (node (lf 5972893705) (lf 8855491083462813499420) (lf 5972893705) (lf 5972893705)) (node (lf 1613893) (lf 15436071014) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 1130517868833275972) (lf 135805726957799) (lf 135805726957799)) (node (lf 83571943997464) (lf 8191246171619522560036) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 15235080355) (lf 8855401018067335692328) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173196812426) (lf 123152013983816) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16108085478) (lf 7231871349203642138632) (lf 16108085478) (lf 16108085478)) (node (lf 963882479503720524) (lf 7969885249331675054128) (lf 963882479503720524) (lf 963882479503720524)))) (node (node (node (lf 1630343) (lf 8043618169236979400728) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 8855473106447699329120) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211543) (lf 7231871351402665394188) (lf 3211543) (lf 3211543))) (node (node (lf 1220629) (lf 8855247889082935050268) (lf 1220629) (lf 1220629)) (node (lf 171528109326360) (lf 14630469704) (lf 171528109326360) (lf 171528109326360)) (node (lf 69825498701915) (lf 1130517866014703642) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424599) (lf 7305793441184017317910) (lf 3424599) (lf 3424599))) (node (node (lf 1270046982634954770) (lf 8264952085320225423400) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 56630687883331) (lf 1008908579568877626) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498697) (lf 6051162634893771505672) (lf 57731273498697) (lf 57731273498697)) (node (lf 92368037019688) (lf 7305766428382346068006) (lf 92368037019688) (lf 92368037019688))) (node (node (lf 99517413499013) (lf 8855491090059883266088) (lf 99517413499013) (lf 99517413499013)) (node (lf 936861435992506508) (lf 963882478899740748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124957360) (lf 7305703361494888349704) (lf 132507124957360) (lf 132507124957360)) (node (lf 1035947770391609434) (lf 8191291221909447508030) (lf 1035947770391609434) (lf 1035947770391609434)))) (node (node (node (lf 1155211) (lf 7896161310237346398232) (lf 1155211) (lf 1155211)) (node (lf 909355) (lf 1053941275965325364) (lf 909355) (lf 909355)) (node (lf 48934106603593) (lf 1130488177992351752) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 7969876222341210996748) (lf 3195173) (lf 3195173))) (node (node (lf 117108257235077) (lf 8264979100320919928860) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592315) (lf 117661971955796) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315920) (lf 1130507971215212582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457381) (lf 7231871359099246788634) (lf 3457381) (lf 3457381))) (node (node (lf 1279038238836817932) (lf 11275321384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453641) (lf 8634058116775067467840) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 6124994647185017716744) (lf 61030076604459) (lf 61030076604459)) (node (lf 954862086109429812) (lf 7969903258232626429990) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 3288670247) (lf 128654404042796) (lf 3288670247) (lf 3288670247)) (node (lf 123159329734800) (lf 1008922873220038740) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 8781532959386884407304) (lf 1859763) (lf 1859763)) (node (lf 6346382606463792283672) (lf 8560289157077627813956) (lf 6346382606463792283672) (lf 6346382606463792283672)))))) (node (node (node (node (node (lf 548883) (lf 702645111464624152) (lf 8560226107782356140102) (lf 548883)) (node (lf 3288670245) (lf 7896071249239915102252) (lf 3288670245) (lf 3288670245)) (node (lf 6107619411) (lf 8855473099850629562452) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 8560181037701221892104) (lf 8523800663) (lf 8523800663))) (node (node (lf 1206988891270258692) (lf 8043744270026546003992) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4362477609) (lf 954862083760619572) (lf 4362477609) (lf 4362477609)) (node (lf 53332287332425) (lf 1130507969201946632) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162411) (lf 8191291194421656813580) (lf 3162411) (lf 3162411))) (node (node (lf 6641530511650192507012) (lf 8486367050803601473564) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12886466746) (lf 128657088397396) (lf 12886466746) (lf 12886466746)) (node (lf 123709958095064) (lf 1130525563401519142) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309929) (lf 7969849208440028119066) (lf 3309929) (lf 3309929))) (node (node (lf 86321998758028) (lf 7822284270745919422504) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729796874309) (lf 1035933474257403968) (lf 57729796874309) (lf 57729796874309)) (node (lf 1126030764498763946) (lf 7305586267904576503816) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 1138760) (lf 8191291208715307974694) (lf 1138760) (lf 1138760)))) (node (node (node (lf 1597587) (lf 94568200896536) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 8043744281021662281772) (lf 128104984289445) (lf 128104984289445)) (node (lf 1531272257522401300) (lf 1080981565830103126) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826438225983) (lf 6124985642184786214924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187975) (lf 83571340247064) (lf 1187975) (lf 1187975)) (node (lf 864788446778294416) (lf 1053941277307781172) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1558297154224275482) (lf 1130514566540247052) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 7305766418486741418004) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 981870489130188828) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 15033204832) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 1130517867491098672) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3441023) (lf 8560036937906308562980) (lf 3441023) (lf 3441023))) (node (node (lf 158333969596440) (lf 918826689671823400) (lf 158333969596440) (lf 158333969596440)) (node (lf 1486246156249423938) (lf 1035944469373550664) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 69826572574827) (lf 7231862342004387381256) (lf 69826572574827) (lf 69826572574827)) (node (lf 1008908580441292858) (lf 7969903260431649685546) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 11074084997) (lf 112160387203096) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 1080958476085919788) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106488855) (lf 8634112174264247173210) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 6125012663782550487052) (lf 3326217) (lf 3326217))) (node (node (lf 3422740499) (lf 7822194192156302082076) (lf 3422740499) (lf 3422740499)) (node (lf 1387137825643986964) (lf 117660629778496) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853197) (lf 1130517865746268182) (lf 14832853197) (lf 14832853197)) (node (lf 3244369) (lf 8781650059574266019860) (lf 3244369) (lf 3244369))) (node (node (lf 119307280507017) (lf 7527046293573482151976) (lf 119307280507017) (lf 119307280507017)) (node (lf 55531042086981) (lf 8633941019886220738618) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 1130531063107223622) (lf 131407143526599) (lf 131407143526599)) (node (lf 981868290710913048) (lf 8560289139485441769508) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 29140078370853) (lf 8486511172588747358248) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 128649974808648) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 8191102041038283653128) (lf 62129856913489) (lf 62129856913489)) (node (lf 1008922873824018516) (lf 8781695110963702595632) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 1188989886728839172) (lf 954846689523990552) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 792728653582860428) (lf 12080414772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653068487) (lf 1053968763756265572) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162395) (lf 8191102043237306908684) (lf 3162395) (lf 3162395))) (node (node (lf 83417800140907063963435012) (lf 116558702215196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576050203) (lf 16107044936) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 1130496975964553252) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440987) (lf 7674737329858134196246) (lf 3440987) (lf 3440987))) (node (node (lf 120409073901723) (lf 105564391079976) (lf 120409073901723) (lf 120409073901723)) (node (lf 127008023044291) (lf 1053944575842664506) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139051561) (lf 7674476113383164837896) (lf 57731139051561) (lf 57731139051561)) (node (lf 1035920282332479528) (lf 7305793449980110340134) (lf 1035920282332479528) (lf 1035920282332479528))) (node (node (lf 810742502000967812) (lf 810742497637990444) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 53331750395977) (lf 8855491109851092566092) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 7305766411889671651336) (lf 811059) (lf 811059)) (node (lf 1080987064931844192) (lf 7969885260326791331908) (lf 1080987064931844192) (lf 1080987064931844192))))) (node (node (node (node (lf 1138821) (lf 6641584554839210524696) (lf 8781623065464292442182) (lf 1138821)) (node (lf 57727112224777) (lf 1080958476085690412) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 981902373222563926) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 7969930263337716285448) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293082253) (lf 8265123213309972791320) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446953) (lf 963869284760207412) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564384981) (lf 1130517864806744072) (lf 14564384981) (lf 14564384981)) (node (lf 3375413) (lf 7674521155976508391444) (lf 3375413) (lf 3375413))) (node (node (lf 7822230220957683957892) (lf 981870486714122268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1130507971483648042) (lf 1859683) (lf 1859683)) (node (lf 3391859) (lf 7674737332057157451802) (lf 3391859) (lf 3391859))) (node (node (lf 120956816359564) (lf 8486367057400671240232) (lf 120956816359564) (lf 120956816359564)) (node (lf 57729259970569) (lf 1080969472141819968) (lf 57729259970569) (lf 57729259970569)) (node (lf 925803) (lf 8559964864919107715080) (lf 925803) (lf 925803)) (node (lf 14362402902) (lf 8781650069469870669862) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 872488965) (lf 8043555118842196099096) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957412) (lf 8855401020266358947884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 121510599237829) (lf 8855491115348650704982) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371))) (node (node (lf 86871083401350) (lf 92369446043676) (lf 86871083401350) (lf 86871083401350)) (node (lf 1080969475564830864) (lf 112162668904506) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 121510733373595) (lf 1130494775867523092) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211591) (lf 8191237155624174780436) (lf 3211591) (lf 3211591))) (node (node (lf 204823) (lf 8855446047466539712540) (lf 204823) (lf 204823)) (node (lf 15235326147) (lf 15033417824) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 1130512370872401982) (lf 61029942616103) (lf 61029942616103)) (node (lf 702645113813434392) (lf 7305766427282834440228) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 2885984291) (lf 954855486690852904) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 981902372551442504) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324327) (lf 7969732104954111623176) (lf 69826438324327) (lf 69826438324327)) (node (lf 119855827861576) (lf 7231979457584931782704) (lf 119855827861576) (lf 119855827861576)))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578930204810) (lf 1035922480751755308) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 103367511432038939215151174) (lf 1053962168028708954) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 7674539165976971395084) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 8486276978811053899804) (lf 14161191059) (lf 14161191059)) (node (lf 99517749035156) (lf 126456722931776) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101304989) (lf 1130493676758532122) (lf 15101304989) (lf 15101304989)) (node (lf 3391829) (lf 7305658333195195957270) (lf 3391829) (lf 3391829))) (node (node (lf 118757524684936) (lf 774711501595705384) (lf 118757524684936) (lf 118757524684936)) (node (lf 116561924366530) (lf 102263037689914) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143297191) (lf 1130534361910591562) (lf 131407143297191) (lf 131407143297191)) (node (lf 1080947482513244184) (lf 7231916401692590342182) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 88253503491431971867082756) (lf 1035920280117870632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713566560397) (lf 1080990361923141704) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 7305676339897124077576) (lf 62129454063665) (lf 62129454063665)) (node (lf 981902375571374166) (lf 8191237178713918963774) (lf 981902375571374166) (lf 981902375571374166)))) (node (node (node (lf 92919001325701) (lf 83569595187224) (lf 92919001325701) (lf 92919001325701)) (node (lf 96768634421388) (lf 12080627764) (lf 96768634421388) (lf 96768634421388)) (node (lf 8191327264458147414166) (lf 128651317035108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326235) (lf 7674611223571009454092) (lf 3326235) (lf 3326235))) (node (node (lf 117108257235091) (lf 10469802012) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 119860458373196) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269373598) (lf 1130512369127571492) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342687) (lf 7674755344256643710998) (lf 3342687) (lf 3342687))) (node (node (lf 8043618171440365453450) (lf 117659019165736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575395639430) (lf 105559827742784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145191) (lf 7231790284410349322248) (lf 16175145191) (lf 16175145191)) (node (lf 94567060275244) (lf 8191237165519779430438) (lf 94567060275244) (lf 94567060275244))) (node (node (lf 92370185240710) (lf 112161729380396) (lf 92370185240710) (lf 92370185240710)) (node (lf 1513262256791060552) (lf 963886876946251860) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2023651) (lf 8560145008904202862600) (lf 2023651) (lf 2023651)) (node (lf 131950455947364) (lf 7674755369545411149892) (lf 131950455947364) (lf 131950455947364))))) (node (node (node (node (lf 1138823) (lf 7822176175558769311768) (lf 8560226109981379395658) (lf 1138823)) (node (lf 7046766601) (lf 8486421102795223040044) (lf 7046766601) (lf 7046766601)) (node (lf 14698569923) (lf 981902374967394390) (lf 14698569923) (lf 14698569923)) (node (lf 2015448) (lf 8191327221019652587528) (lf 2015448) (lf 2015448))) (node (node (lf 112710479093893) (lf 981868290106933272) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833321) (lf 1035926877187637300) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272277) (lf 1130534357481406472) (lf 15101272277) (lf 15101272277)) (node (lf 3211577) (lf 7305604288900155785236) (lf 3211577) (lf 3211577))) (node (node (lf 1252047977019793426) (lf 1053928081825792028) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12953567408) (lf 131955757547606) (lf 12953567408) (lf 12953567408)) (node (lf 15504007363) (lf 1130517867088445482) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 6272640672762163413028) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 963862685005971496) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 1008918473160097864) (lf 57730333745161) (lf 57730333745161)) (node (lf 925797) (lf 7231817306008113594376) (lf 925797) (lf 925797)) (node (lf 15436144742) (lf 7969849217236121141290) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1409392645) (lf 98966247473176) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8634058105779951190060) (lf 1400875) (lf 1400875)) (node (lf 990910679573217476) (lf 8486511200076538052698) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3227907) (lf 7969660049559096819724) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 7895963154052764991516) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 123157785346106) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 1130488178931875862) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 7969885233938512265236) (lf 3342663) (lf 3342663))) (node (node (lf 1677893641) (lf 85770363502620) (lf 1677893641) (lf 1677893641)) (node (lf 14161633475) (lf 1032292) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 1130525565012131902) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 810731504870522904) (lf 7969876235535350530084) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 15235063971) (lf 8265105207707556298792) (lf 15235063971) (lf 15235063971)) (node (lf 1053954476615417994) (lf 117656200593480) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957436268774) (lf 6272640657369000624136) (lf 131957436268774) (lf 131957436268774)) (node (lf 128652189450312) (lf 8781505959779352690736) (lf 128652189450312) (lf 128652189450312)))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 102266661453876) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748167) (lf 1080987063388242016) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277077) (lf 7231862344203410636812) (lf 3277077) (lf 3277077))) (node (node (lf 12013756563) (lf 810733701544968220) (lf 12013756563) (lf 12013756563)) (node (lf 3557105689) (lf 13690830920) (lf 3557105689) (lf 3557105689)) (node (lf 8265136760400524181660) (lf 1130507970409906202) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3539285) (lf 7453250300183650320406) (lf 3539285) (lf 3539285))) (node (node (lf 50029725442067) (lf 98967321215016) (lf 50029725442067) (lf 50029725442067)) (node (lf 116561924366468) (lf 8265123232001670463546) (lf 116561924366468) (lf 116561924366468)) (node (lf 9076870067985174806694) (lf 5460866824533992112136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 954848891969896476) (lf 8191147093527231856678) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 99517413499043) (lf 8634112146776456478760) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510062301325) (lf 131949851967560) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507191877809) (lf 8560054936911655288840) (lf 132507191877809) (lf 132507191877809)) (node (lf 1080981567373705302) (lf 8191246185913173721150) (lf 1080981567373705302) (lf 1080981567373705302)))) (node (node (node (lf 756683911430455428) (lf 918817893578801176) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 909361) (lf 918833285130944564) (lf 909361) (lf 909361)) (node (lf 9076798001593970114710) (lf 1130480481410842632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 7305793435686459179020) (lf 3244321) (lf 3244321))) (node (node (lf 99516339658901) (lf 10470015004) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 128656551526476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338137) (lf 1130534359360454692) (lf 6510338137) (lf 6510338137)) (node (lf 3490145) (lf 8560262110191096102934) (lf 3490145) (lf 3490145))) (node (node (lf 1946378253) (lf 126455112319016) (lf 1946378253) (lf 1946378253)) (node (lf 40136939708425) (lf 8634031095177303195712) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582760) (lf 7969660047360073564168) (lf 131957033582760) (lf 131957033582760)) (node (lf 1053936880133685292) (lf 8191246172719034187814) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 123709085556881) (lf 981901275455766612) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 7969876220142187741192) (lf 2056403) (lf 2056403)) (node (lf 1080992562758418538) (lf 8560226106682844512324) (lf 1080992562758418538) (lf 1080992562758418538))))) (node (node (node (node (lf 1204363) (lf 8486258962213521129496) (lf 8560289163674697580624) (lf 1204363)) (node (lf 97318121824393) (lf 954857685714108460) (lf 97318121824393) (lf 97318121824393)) (node (lf 1531272257522516036) (lf 8855446079352376918102) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056411) (lf 8781695088973470040072) (lf 2056411) (lf 2056411))) (node (node (lf 7526974222789667537028) (lf 1008889887871205400) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751733905) (lf 8634112153373526245428) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008925627905638552) (lf 1130494775330652172) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3359035) (lf 7969732111551181389844) (lf 3359035) (lf 3359035))) (node (node (lf 7895918115861830975622) (lf 954848891365916700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581232) (lf 126458467762266) (lf 1581232) (lf 1581232)) (node (lf 1053968771877191842) (lf 1130534359763107882) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3416479) (lf 7453232293481722200100) (lf 3416479) (lf 3416479))) (node (node (lf 4362313753) (lf 1080956277062434856) (lf 4362313753) (lf 4362313753)) (node (lf 99135754527527676485861384) (lf 1080976068271767624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 827437) (lf 8559982879317617229832) (lf 827437) (lf 827437)) (node (lf 16107266160) (lf 7453376411968333201450) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 4630683653) (lf 8855247886883911794712) (lf 4630683653) (lf 4630683653)) (node (lf 3959775267) (lf 8855446056262632734764) (lf 3959775267) (lf 3959775267)) (node (lf 990910679573102740) (lf 1035947767908565082) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 8633832917002489233436) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (node (lf 9224362949183415074970) (lf 1130500273559961622) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195211) (lf 8191291198819703324692) (lf 3195211) (lf 3195211))) (node (node (lf 729113) (lf 1053928083168247836) (lf 729113) (lf 729113)) (node (lf 55531042021443) (lf 131957099724906) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 1130525565414785092) (lf 131407277777095) (lf 131407277777095)) (node (lf 83572212432920) (lf 8560181053094384680996) (lf 83572212432920) (lf 83572212432920))) (node (node (lf 12013887651) (lf 963862687690440744) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 1035951066443415624) (lf 1679437) (lf 1679437)) (node (lf 16040935654) (lf 7305658325498614562824) (lf 16040935654) (lf 16040935654)) (node (lf 112159246549068) (lf 7969930285327948841008) (lf 112159246549068) (lf 112159246549068)))) (node (node (node (lf 1122313) (lf 837753102030815256) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 116560312827956) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415303) (lf 1035951068054077536) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227927) (lf 7305658327697637818380) (lf 3227927) (lf 3227927))) (node (node (lf 29139004497941) (lf 102265050841116) (lf 29139004497941) (lf 29139004497941)) (node (lf 171527303921688) (lf 15033172040) (lf 171527303921688) (lf 171527303921688)) (node (lf 69825498701911) (lf 1130522264061280282) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473751) (lf 7453367393773962166294) (lf 3473751) (lf 3473751))) (node (node (lf 1270064574820999186) (lf 810740298614734888) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1468220762355195970) (lf 8634112156672061128762) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 57731273498665) (lf 6124949611188743929864) (lf 57731273498665) (lf 57731273498665)) (node (lf 954855489039663144) (lf 7453340380972290916390) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 6641602578041397330052) (lf 1080956278002286632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 990906280989769868) (lf 1035940071327170636) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507124760752) (lf 7969786148149640167432) (lf 132507124760752) (lf 132507124760752)) (node (lf 1053962168901124186) (lf 8560226103384309628990) (lf 1053962168901124186) (lf 1053962168901124186)))) (node (node (node (lf 1269899) (lf 8265096191712208519192) (lf 1269899) (lf 1269899)) (node (lf 516135) (lf 7822338320538517733428) (lf 516135) (lf 516135)) (node (lf 48934106603545) (lf 1130493675550572552) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260709) (lf 8560172032700990390284) (lf 3260709) (lf 3260709))) (node (node (lf 117110136316053) (lf 837755301054070812) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956091) (lf 119860995244116) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212121) (lf 1130511269750145062) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506533) (lf 7305658335394219212826) (lf 3506533) (lf 3506533))) (node (node (lf 86322065875085) (lf 8264979106917989695528) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745223) (lf 981890280339488832) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 6272568599774962565128) (lf 131407411962027) (lf 131407411962027)) (node (lf 963869285364187188) (lf 8191264187117543702566) (lf 963869285364187188) (lf 963869285364187188))) (node (node (lf 26940786663433) (lf 131952938975276) (lf 26940786663433) (lf 26940786663433)) (node (lf 131955422757008) (lf 1053958868151599188) (lf 131955422757008) (lf 131955422757008)) (node (lf 1728691) (lf 7453376393276635529224) (lf 1728691) (lf 1728691)) (node (lf 6641530511643681980440) (lf 8781695121958818873412) (lf 6641530511643681980440) (lf 6641530511643681980440)))))))
set_option maxRecDepth 524288 in
private def p29965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18843918b468eef1874040807d04d61dda419c69f2166442466a469f8d3e444488a911d0d3e187c30e8621060e0c341498197033628dc8698cb719c2334c09784e109ba448c4198a2d147a087c249814ea24709e4668511d8d3e18743108a5305260c1a391c61d16820bfc568469f86361874568911d0c3a1a7c17f8b408d3f17b488e91170c3e187459085f90bda0b2c6758a6b058a0b0416a82eb10aa1a7c30b849b0e4611e458386cd211944862dd8552a22b445488ec61d0c422af2859c621032642ca88ad1152222447288fc60709be18b288ec25521a608e46695115a22a335c12a81e90472343a0f4c07f03d1446e0c9830ca22b0bec88a82ff2233187418d8ad0a22f089c30a51158c3a2d02863c191218d05fe03f861f0c4205fa889c07f0c3e18840178031194a32cc0bfc0cb02fe05ba888c1932195443e669857d19b544360fe8cd0a217410c63e5109850a2d62883c5f50bda18742df85bb0ae21552882c27104e633e2881c621060d4406022807896c702c45b150c181963522656c0a90156430264dccad193205d464d4cad82f605dc65646878e361a1a87fc61f0c3a34548388d12a1fb00bc04450fb8cee43e638b8640a1ef187c30e8c8d20e2322a87ac7230d3d43ce30e8b41167e16ac59c4d419a0614cc6a0464b8e3a192a878c04d01391a2638e868896c701f4021809c91b3233c46c81cd12612d7e310861d16c6169c5af50ef8c46010c022818ca1db1c5c35843cd80fa187c30e83cca1d70c9c874c44b06c9431e03f90c6a1cf02fc0628d4919a5439603180010229412e023904aa1c7011403950e1810602ba346c7170cbd18e631c868ca1bf1c6c32d4b598c422d62336c7090cd933be31080a9216533b66768c7f06ee33ba5acc31f060d18c6310861d21c108ee310861d047618c403e90df1a562d6413490e18372094a5accd2b00b618c403e823b0c42187c30e82611a3e2d64183830d0526066c0c981ef1aaa338c01483bd1a9e128c2bd89c296b3437c695805b19ee18c45ac81f70416436464b4d2b9a164384695823b0c62098413c8d1ea1c309cc68550df8c6208ec13182651a3e09c469550dd861e0c1a86dc05700e932d631090b29957015c03946318c6202ac86546318476436c3188d1f04da32ac86580ad04f2342c10c81ee995708ec3188d1f04da06c413c8d0a8c6b1c743344631995608ec86d82550c42187c30e825f04a633dc0098025005206e401c8d0b1a92338c0bb80870c9218c433386350612066c0cb83bd1aaa33346a780c50946057a31acd4919ee08ec86d82550bf20c3c14982cb03f232ac01c862319c6062c0bb8087115a192c1628635196a19d40838127034d436e310861d04d609bc861c0810366094a5acc23b0c4202a41848299063d281638d86ac847728148698d1f219602a40cd8197032635546668ce3025e430c06286210c3e187411c823b16ce05745ac866709ba18c433981a8a1b3010c03b50d78c42187c86ac07f02d9430e861817700fa32aa6a4c193215928a632d871b0c79194e38e8652940b28a4865861f21a6347c30e85f70bda066c0cb81931aaa33345028d4f20e2352423b844b144d28a651489f90c3a164452950d38c421874868c081049d0f361e683b8a19f020c1de4a299452432a866c6390d0928a6311861f0c3a17dc2f680a90156066c0cb81931aaa338c27084dd0946430c6a79071077211dc4648a2903160f3428450cb8c420c32863c6210c3e431a0f4c6210c3a093a0f0c1e1002607a2864c07f218f03440b850c5844e0c7a502cce30c42187c30e84a3146e090450250c382e605d40bb8cb519564306025809ca17f1884056830ca17b188485dc0a9061942e602d90b7836207ba85ac057216901e602b80788e1717b430a463b8c761c2a85ac62100ee02a405b90b3863e0c22858c04900ed42be024903ea15b188430f90ab80fe05c2854c4d1086d429e2478616837b06ec0de8600a14b15cc30a50a38542178a850c60906b6113a84fd063005542760cd830aa1371b4421050998c1a125430b509781ee425615a82cca12713f4367871f0de5424615a908f81fe0b32846c4050841422e2638624a01316ac1ad90088e231c442f546d18e321b42844c56f210f182c30a46e38d9a1c8c37146138ade184a842c44f21071b3436cc7230db1420615280ae8a3f0094013851ea0ff131c1d883daa0fb11f483dc403083d39f673e825d1f7506d60da81b305f141e617c9077810206cc126507580ae02dc1128072a0e70cc41da507181060cc41de506fa0de383c1bd8e02a0df41ac709837f1c0141b6083802503c90be631082f8a0d70e441bc8e06a0d31acc833c7090cc1419615a82caa0c706d40db8600a0c301741b4505f810618741de505d8c1a13aa82dc0cf0835416626683dea0af182c30c505581920422829c4cd07c541462bb904f8c16185a826c057016e089403b504b80ae08a403b50498d5a1c6c361447581da075c01543b581060ed2237c4750be211ba823c401208b02a42775043991a128c649503981060cac81c504180ba0ca41b5503f80ae02e403b503d80ae0daa81dc057017201d281cc3c9076940de26a8624a06b06e41255033899a1892818c54f20551c863918720a05f03640b5502d881a103c015502b837207d2814c4db080e1292813c35b0731) (ReplayFast.packedGroup 6 0x44c0bf819d19fa197c64f866b04f633e2651c61d0b7e15bc2dd466ba28609d467d465f82fe3344001812d015618743108177034e0a1c33c82e70e1233e4327824f04aa00bc0434287818a0a1c0ae43d582fe335c062812d015a02ac30f861d00ca18f438d862f0cb6002c08b832108820ef4698832706d234ba17ec11302fe067430f83d51a660bf46968377071a34bc69a845b0a0213aa1eac37d0726197c697845b1a690bf60bf8cd7018a044c0ce812d01520bf408b865b0e361924339866b035213d41fe83bf07aa43f4652466b815202ac0ba81771966329402583d5013d0bf6056861f088213ac2808d35088e0bf4697465f815a0df41c48d2f1a5a0bf61948368850f187c33586690e2e1c7432f8675022e06a4131c44109ea13aa001c30f025a05fc17e800319a244bc32d871b0c9218f41318ce50066082c0314263815202ac1438063005a00bc64f90e3013a33ec1319104850f05fc668830f015207dc1438cfb21c60a9c64f8255005e33a2001c17f04e6000c0ffccd503fe333c89c868584f2334a0ffc12d02fe18740fd81ad21ca0a043768ce30d0a33d2001c27303fe04b4897865b0e3618f40018ca3229e00bc0fd8062800704b489786610e121a0c32d871b0c7a187413c8ced00c60a040018033195e33d60f58cf38a5216fa676c0a903ee07ec10282af050232bc2ea8d1d227233d2674c177010d32be68f913919ed07fe0968ced225e196c330871b0e1218f43418cf103ee07fc0fd914f228643c413c8ce685fb0c3c17e862302fe062c0968ced225e196c38d863d0cc21c243418cf103f607fc0fb865f0e2e19ac0628173195e057c0ae84a319e633a46948237033644f2679d14321e233cc673819b228e33aa678c12d0c3a018c13982790502000c0198ce903d6450c29485bf1a3d33b60bf827304f233548a18cd2995f05cc096817f0c3e187465787090cc219e489781190352336c22084f520e213ac66c844b19c132be311817f031605cc096864319da018c0fb81ff03f633c465780c5218533c68868cd499db1a0c311817f031602ac30f861d0c4200d467683b9079e026c12782791a2133b6019800319e233fc0fb81ff19d933fe30e81eb04fe0a042948d310b7e34aa657c62302fe062c02f806300ca07dc0ff81fb195e33c4676d0f11a4932be055861f0c3a188483883b9079e33b404d90f1049e2d6489e42fd8c4605fc0c58173025a02ac30f861d19a20314897865b0cbe1c6c38b863d0cd605740af82fd1a0641c41dc83cd079e34046828cff06fa308601a806485fb128c683819b05fa33f20bfc0ab0c3e18743108193032a444c8ad8c2119fa341c8b0916319f207a41298255004a05bc0b9817f0626454c67d915122861c2464f864f010d05fe0969161034e44a433c913f0e1232bc327817f010e327a610d1672276456c0ca8193218e45a4687913b0c4617b430e86210bee0a0c13a8d1f1a1a16fc2dd85d70a9e142468b84771a2613e42258c2106022d4a8b4c19322d245ae13d82711a4145a68b3915b02a61a7c0ca8193218e188c2f6861d0c4217dc13d827d048234ec2df85bb0bae153c2848d3308ee34bc27c844b16a5459e89d8195032634dc13d8d1aa2cb153c2df5163a226064c13d8cfca2c300bc0188c9f02fe32ba8afc035071e01928aec2831a3d456e8898193218e32ec660913b04f632f28acc37706c1455e27c83f2a2ab0c3c157514b8c3a15042df51138326431c889827f1981444e8a5911303fe07ec8a7c27919d1452e8a5911384fe444a872c6450cc64392889c193032a02ac30f8621222634dc09680630c7a1904321871b0e2e1c2432d867722a2045408c8b25017e137c8a751538c3e188459282ff1569454633c86610156187c310812d022a046405f84db229f05bc0b981a8a29707ec13f914aa29b1764155514b832633ac89c914984f2343a8a3c0c505ce430e0ae912f0d1a19aa391c723168d33a630e862119d2430c6865139836644e28a2c1e5036609aa35bc6a70d6d450e03e861d0c42098412751418baa16ea89fc0c3018233448638cbaa27b34341738d20a277020431851398c3a1884040825f04a144de87d81a6a24317d42f6861d224144d605482a6a267021c0329131a1f21932897c0c5022944b620384db094d44ae26d8c5882db01fc311861f0c420a9c05480b302da42b685680cb031d337e03f86230c3e18840088051009a337a350c71f0d4144a60d38115224f1a3433b511980ae011405b8076a21b333c878c0b304ca0a9a871c07d0166099487850b38022010c66fc18f02dd28b605480ad21c51a7e34f8723145a1e6e17d831a8e5b175c2dd469f8c3a188455e90b30c3a1e6c34f81f70bf217b431085f70e5a29ac16582cd00a2430485b910d19a233541008c7d061a41d40a481430336337c2388cb719c2111458a472d8c3a1a7c15982eb0d4a1aa4396911905ae215288cc61d168217b430b8495093a2c5488f8b2aa16742cc88c5115894e1c94372c71f0dc942ce34f8621061e0c1c30f85ed0c3a0b645a08b2110aa185c24a849d162a13ac2708d369067335c8638cc08eef1b8437c872a8d9f1c7c367469f8c3a25e488a869f10661ddc8598d2104e2343c318912584e633f2891c3bd1a61447630e862104a542ce8598723861e18743108723157942ce18c8a2d8c3a)) (q (ReplayFast.packedGroup 6 0xef4687832b07c602bc0598cee8cc3054c00186230c3a188468a8d311a960204318824f0612340c10082731a4a450c14d829303160f7c460850911760fac459415789460b9c3308157010218c433483a88d7b02d413746698c42020430e82530052187c1de466185ce16c61ac861d0b620f943208275001216ea320c5f50bda187404086310b7616fc2e985548b63128c00186230c3e18742d4808307720ef4014832b07c618743108275015e094c0598d0c8b5334540408631075309fc681417f9a6e34cc65284a31405002668685d71a2d000e001817f0c3e187400483a919b241c46668c9e875300240018cc10cc20024001913b0c42190438f8197047609f465e90e7025a0ea40af86690e3a19d467843a9800644ec32080090e3e08ec13e8197197a04b44bf90ff0cc202a4055861f0c4205cc65881771942438c0258cad19ce027c019820b077e018c31e871b0d7a0ea42d485b1060e0a6c62846418006002432081970e3d330e66484a3198933060cd871f8e3e09ec13e8d2f199a34ea38fd13b1a1e344c66683d48cc319840cd800322761c7c60bc3d519951c7e004800322763334689827b1a5d1986004817f000644ec0ab871f033a190413e823a8c8325fc00180090c3a16ec8a58ccd0cc2175c6618d470d8e350c09682170e2e0e5432080688e3f000c004913b02ae065c13d82868cc300244bf80030c3a16ec8a58ccd0b82175c6a28d470e3e350a143c61f0c3a34bc69b9071094634c20abd0ff0946346a004c17f000644ec004815719c609f4669415782ae066c670415799d2305c6768cc702ae19840cd828719811986676800902fe000c89d819d047609f433080c51979055e676800902ae33840cd8660982f33b4663800902fe000c89d8cf719ea0d6430f85ed0c3a17dc23b819d182e08ea67bcced198e0024001913b02b6198467ac19b19951986001913b02fe02ac30f861d033a08ec13e8cbd1a36112c2518caf1a2a19841de870906420cac359835f06ee3442678d0dd034d33b66638009000644ec0cb8cca99d709f46874ce98012338411d819706b2000c89d861f0bda18742fb8477182f09f465e8d1b0896304c2d88c1699c3331c00480032276332e687827d1a75331e0048003196f44ec1ea4cb182ea32c2657c12d022d327e001913b02fe1ac634f910f19c50f5613d915c850f04b414340098006452c89d800907aa09ec68e43d58156000c89d817f0c3a16fc294800907060f542dd85c10c3e327c35883f309ea32bc35987090cc209ec6698d1b033213ac65e8441025a031408b4caf8c3e0d8c1b08441064e13ac65746b1801225fc30e85bb0bae000c89d86b0993f02ac001913b0c3a16fc294800907060f544bf85bb0bae17048ab86b184f6345a1eac61f0c3a1b1c38b86b106c20c84193827b04c70ef468a400992fe18742dd85d700060d640bf913b0c4617b431085f700121a7c66b8cd319ba065c0cd850908ee32dc67084f9089609045a9400992fe18742dd85d70b7e14a4001914b001234e46a8819703360df46658ceb1aa500261c1897f0c3a16ec2eb85c10b7e14a430f8cc709b2066c64f8d33025a031400483610d5a1acc38d87090d8619841f98263022d0026002800907a9331e1c1861d0b7e14a4663813b042e01a431e871b0d5a0d841938cae998f0e0c4bf861d0b76175c2e085bf0a5233a40cb8cc719d703146674ce98156187c30e8d3309f20fcc36387170d620d8419083272245331e4bf861d0b76175c2e08cc709f204ec10b83f300d2339687c86c6999f04b4672497f92fe333c5ac8d2099cb112c08b906906c5333e001913b12fe09ec6864ccd8c3a4592657c0ab0c3e18746a69071077a3514190832b195d32fe89d88328cd704ec3354cbb825a44a264fcd3703323302501c3cd1a61270618982e7140525fe001913b16b220ce8b582751a1d1c7e27c839507e5000e30e8cbb0b7627040cb871f000605fc05586230c42327c13f827304f220cc69b8d0f1a42093c4bf91430bae0a5c69c818b194a14246998205197d327e30e8cbb0b7627040cb871f02fe02ac311862119a233f4683827b04ea33e467d824f12fe450c89c85d7052e34240c58c9f19ca1424682820f197f05dc27c88ba997727040cb8cb3996632e6140828319f932ce685827f1a7532be8ac8d3e9383000c65d89c1050233324e0c00302fe32dc38f8cc90156187c30e8621195e32f41298029077a33142518cbb036632e40fd824f0c4616ec1398cbf0bae0a5c663850909f22702657c00304f232ea4bfc61d22811c7e00181990336330413f8cba8e1f15f4687465f8e3e1c3c2f5465b85fe259217ec5d9055d07fe30f8ac8800705fc05586230c3e1874310800305fa066c0ff8cd11a0e196c183865f1a1625fc149827d19f2094c8a191390052327c0c58ce5077a05dc1058d03094622e24bfc0ab0c3a1884127827d19f1197e68380ab0c46187431085bb0baa0a6c2eb82a11a12093c6828509042e33e427c894d12fe08f44e4465b96b20bf20ffc17f04e607fc139812d018a44bc894865b0cc205dc38d87090c7a1a0c64e865f229d32760fd866b8066018a32fc65f193a44e413c8ca08cbf080467842fd800604b40bf865f04e619ac66b8d21018a44bc894865b02e605dc38d82fd194a18f403290e3006633aa335c27f0cbf) (ReplayFast.packedGroup 6 0x1f6c697805d20e234c4057861f0c3a020438787de8fb7280c67e861f0bea17b41ac85330aae1f6c3ee80ae8e5b187439649df8c6e277c6594b4b81761fe24efc61d0b76175c13f8d0491831abc35fc71d0d7d1fe604080ae8f53020c1dc46378c6e1ea467e8d2f00ba32cc001861d0b761cfc8a447a99966055c001861f0c3a18841ea85bb00ba175439f827f1a1233e41ca823e8e7f18743108081049e198614e80ae8c6f0d642d6c3d5196508fe1738b4a82af000c310830d0b5a1c7c4bf8cb90c3e055c00184ef09e608fc50186370cc219a60018cb48cc3055c11f861f000613cc27786370b5a34bc69085b1220916b62d68661000608fc33490cb22d519862d6823f0e7e19842d683590aab17d42f6861d0b7616fc2aa85d31a0a09cc69346618b5a187c0ab800309de13d42798441047e0df4330913b16be280c5ac8cea8cc316b430f8157000613bc27a84f3088208fc330873f997a280a330c37d16bd16b630f8157000613bc279823f13be16b43308a0304fa19a689d86210cd1198600186230c3a18842dd85d70baa34cc2868d510612124c1c188c102761cfa2d6c0030c3e055c27787a9047e1884330823f02ae187c00184f3088213bc27a89df06fa2d7c501832706be1ab438d86c307e60fbc1e183a32276187413e85ad19421fe45b3c0b319612d7e30e85bb0b7e17042948b6693bf0d6411f800307aa280c4ef8b5e96c3187c82f4b5f84fa0a046598cf91a0a020405d90bf015d277e11f835907aa280c4ef8b5f04fa327a5afc1570c3e000c279844109de13d411f835907aa280c1be85ed0bea155c1b18b5f0d5a056438d867316c1327e1ac861f0c3a18846a0853301060ef467c802904a52d7e5af8b6786c641241f949df86fa08fc1ac83d5140617b42fa85570c3e055c00184ef09ea13cc220832706be1ab438d86730d860fcc1f783a313be05645b0c281193d277e2e0861d0c422d9c2d58b6093b327644ee85af13bd33064eb89d90b4e276a5b2cb6116ce16ac5b24b618c422d7c5b04cbd84ee0a0467d4cb180b602ba1eac5f50bda18741ea423f84f608fa2d4c5a90b752d3e1c483ee8f53020c30f861d077a0cac00e83b902b602bc05990528d7b01a487d81aa8c8313d41f945a98b7e15042f143d58b7616fc2ea8554847f055c2d4861f010618741de80290c42094c30f800309de13d4041861d077a0cac19083b9077e0e8487f8d110c820ddc356871b0d860fbc68b823f07a916a614185a88c83000c30f84f309de11041af838106fa2d3a318c6230c3e13cc27780af08b602ec28645a982ae16a468f80810c6219022d4c0030c3e187427784f50f5244ec66685bb0b7e344c2e085410b52347435683830e361b0c1f986bc8f53000c3d48ca784ea09fc67d45b18c3a16ec2df853f0b62178a2d4c61f000613cc220861d0b520c9c6798364969f345c2808d188f53187c27984ef0c6f188c2fa85ed0c3a16ec2df85d70baa155422d850c82af055c00186210f5218da12bc5a517a9055e12b8157169e09f45014c9f8006188467e8309061e04ec0d3415b8106187c30e815a969f09ec12b49c1865602cc1f1415b8176056c1de4669861a343a12bc9c10cd2095a5a6c61d0b4e16ac5af81591271280e11d8d3a93831ea44bf8d0e8f53055c65b81570c830bec65942579382055c2518d4f0006188432086611a2a188417386270f561ea405780bb04ad19060ab84a30c82353a4e0c4a302ae353c00186210c8234543308d4f05ce189c459cd4b0c46188428484f916b9190604086310502340a11fc0830c3e18741de801d0c8216ea0abc157047e346c0ab80030c4209ec31b4287864e098e1be8360847f18742dd8157000618840408631049e094c683801b015e0a741398d2882af128c001861d02ae16ec2eb85b1047e34541388d24847f187c30e88b282af08fc0ab80030c46187c30e8263010641c41dc83bd003a0cac05783e30166142414389c106fa0ddc69e49c18c422d3c26e8b4c84c708fc131497f8006432a460d0bf210122ce04183bd003a190235ec275001116c630e86210102094c00d85b0847f09ec251861f0c3a16a411f8083003a0ef212bcd251a2a0bec31080b5063a329c13582571381190630f861d010622cc1dc45b18c3a1884040824f04a602bc0d986bc847f128c2d486690b6243fa0abc1570006188411f417f8036005c129415782ae000c30f861d0b76190404183b9077a0fe40adc01d015d055e30e86410106187c1dc8623077a0cac1f1801d0cd241c40ab84a302fe056c00185bf015e14a4059809111820a1c4bf8d332212349a143c2872212348a460d0ff1a2e32f41be8cce8c83055c131c4a31181055e251861f0c3a188417381570036005c00e825304c505fe001862102fe08fe11f8637861a34da11fc2e71a360204318827f1a0d05fe02c80030c42055c0bf830d050d05fe02c81570946056c0ac80030c3e18741ac864114060f94865817f1a6200bc04183b9077a0efc19080890c9a1c5c31b823f0015280e0ac84a300b2055c1ac86410c3a128c46080830c3e0ee431183bd06560f8c02c8003015e02cc048897f19de34ca4bfc15906fa090448b48c180061884330c30d1a61190602c80030c3e187433086411a2a020c1dc85bb11670fe4057466180b2000c311861f0c3a198404183b90cd2))) (q (q (ReplayFast.packedGroup 6 0x5dc45c820303f234748258ce68753000c63e910b18fe31dc062803902ee021c0af864904831c6c33341718006320413c8c82801300240b88d2104e60f520b8c00902e20024653416d83fa259a094c623207e0f7a039c0c102520452004c00300e6002410f8241190d0026039805b0012000c0b68c87016e0ea403b416d80e644ec02d8009063605b485b81ef04da090400980b300ed09061208072877316b468d4241a2760ee20f4c02700220d4a039c00900061ab46438073045615540f48297048232ca039c003190e0ea405b80570bda01fc311861f0c3a188403985552286094c012816f031e1b0e0a486168d5b17b438f86ad04561852356c0090e3e0ea4318c0b7077b015c03b43a9808a01fc311861f0c4242ca120c61d0779055e023904c8013055c89d824100110d56014835486d306c40f1424182ae05c40ab805b000617d42f682410d5a0ea4643821f06d20ea469881572276343c3568a030afa000c64380b7043e016c86c891887531ab4120815700b6000c2fa85ed0c62323410f83a906d30da439185d90aa207c4009903e875318c40018c8d02ae1ab41d4463182ae090435686c3043e016c4198369016e087c47e85d90e450da605b862300ee003c00a8043009218c41b483e109ce0ff247ec05b0bea17b42a889df03e120ce0ab86ad0d860ea639185db016e087c02d81f30752004c0f74723816e087c18d82ae8d87000c64b80032276320c18d87228d5b055c02d80030c3a1cb466685bb0b7e17042ea852911fa321c6988d331a5e34e410f80b7064e0dec1b086ad0e361b0c1f883c1106523f60ab913b077222ce05b821f0c6f016c4ef81ee8773000c13d8c828483055c89d83b91a6234dc2518c171a6e44ec39682411a650ee60ab913b0c420ee46a68d1505ce18dc6a7862706360c445a446378006323405b821f1a9a016c311861f0bda18842fb872d199a14246a588b309f22d5c2708b5308da11dc0a38073008a010c8778c9b11f90ee60ab913b07720c6c31b897f1a3518de251863712ff0b9c188897e8c6f187c68f862706222dfa1dcc157227617b439683b9016e087c18d82af0baa18521dcc00319060b9c31b424f809240ea0abc24f19fa055c1dc47238c3a18841738722955f1694625497f8c3e18743108b45168e128c2d6c57d1aa90ea62b8807680eb015c03a424f82ae329a03ac49300e9055e0ab8cd704fe33420abc97f0156000c2fa85ed0c3a18842d68157190e093c55783a91a1d2abe0ab824f140625fc67e8d310006321c05480ad0bea17b430e857d155e010c33485531a7214bc59c4aaf8c461874652818b02ee23ca48ccd331a62188c30e8ca507be062c1e181771231093e0ab8003190e25fc05480ad0156187431085bb0aaa093c129829713bf004c03b4833a16234b20abc15719650ea6129802907511c8e2be87228753277c2a9903c82af0ea44bf861d0b761cb405586230c4215548a1824f07be0a6c0c58157155e056441946378c461424001861f0c42442c6498637191d2abe30f861d0c422af455a83a3155d25fe31085550c3a0204129801b000625fc46f8c869383270487985af0b4a2d0a4efc0b70036004c33446578bea17b432b49c18c3e187458f8b3907462bd24bfc6210aaa1874040825300361c7c46fc0b7015d20ce31087df91ee237c17f88e08e7f02ec057471f800609fc6404669845601da32bc0770456154a004c00919b518de27c8b568b5308ac2ec85768af7050c03945558aaa09ec13c8cfc8aab155468743bda24216da0adc7090cad000e4bf800302b60ef41eac17119f90ef60ad8003077309cc6904171a2760ee2001c003196e0ef2004ccd30af61a7a001c15b0006188c30f8621001201fc86b81710032032c1de85a9015e02d40c743bd82b6329a004c15b001209d466a43b9a2d620cc686415b87aa000c311861f0c3a1c7c89d863702b619a41f2808307720ef44e08cb08e3f0f5465946378c46187c31086368cd30024358415b80121a7c0018cdd19c6056c88743d58012000c311861f0c420f5466b863780fe435c0b88019019618dc05743d584f6002400186230c3e18841ea913b19a601fc86b8171019632c431bc0b3031d16c6502863c87ab000c30e83d50b76017439f855584fe33e20ffc6350d5d055e8a981fe801300243348637001232fc659800922d6055c00480030aaa34bc2d88d0e8aab09d431b415786b2055c00485548c6f18dc00486688c6f002438f913b0c6e343238fc009194e34820abc00916b2055c3ef8cb302af000c310830d07ca00242d481570e3e44940ab82750e3d266630e85ba8e3f00246908d23199a329a0abc00916b2055c38f87dfa276305a38fccb302af0df41ac83e50012055c30f85a9220e2664108820119f516a630e85a88c6f00248b5423f8c3e18746288c4d0b5e3122004c0030c420c3411f86372276305c142861d0b761cb4004827b1a6508fe0018621061a18dc38f863722761f7c60b837d0c6e44ec4ef823f1a6d277e1be80030c3e13cc277844109ea2d7a11fc1570c3e188411f8d1a8fbf18dc89d815709b209023eed12703551f6e6278c3909be304a387c61f0c422d6c5ab84df16a109061f2862309f2142430f861d0c422d5c61e8c3904820c04687463780061884186863713be34cc05d81570006187c30e872d1406) (ReplayFast.packedGroup 6 0x9ec7af815d006600c478f8ea118f2438a0aec3a300c60c3c31e864321be090433c81a916b63b440628caf02ba057c26d82e51efe066c18241af89a218920aac0b302e605d48718ea11e3e012c0d78033013a027c03182550c7a18fc343867d04f6090c0e88f5f05ca05640aa862f060e340c149862509a2131c1ec89ad067e3da201ecc4f1e9202dc01e8a271cc23c040bb8c9103ee00e412c820d010e3e0413e864f1f0619e42ea9155034d2d1e5b2815c944f00f40fb8c4f0ea702dc02183bc8e370c0c05746898b1617f40db82cd03c900f67808f490d1239846278a27007a3242326c0210ea603dc0f2403d82ee00e412c8087007a1934750868d02861c6a513ce611e0205dc05b857b1e3e00f43868ea08d13313c7808f4904f63d7c3448b468e7f066c39f46899a06329478f807d016e015c3448a27007b06bc061803d058a039c328865904821a041b78239039d329602180b721c632861328c9fa06e0282513cea1028605247688f7d018a304c513468980fa02dc02b817302ea2d8c8718ea104aa3c7c0a18149035e3b447be8a27018a111427b81170cba199434486a7048605642714c9b8212044406682ca992f16f42dd8c958a2a162a649c0b721b532460ab8f1e968f02dc5a34c4f989e3e4c13c8f52991f03240924c8d8c9619d2645c0470779039e01e82c501cd322609d8dd0990f0cb41a94c858022436a627c273189d320e1949060990302242d0808698ff00b4025804d009e018c7518f2b1f3618fc06181ad058a194c33e800b01d20cfc0e94c7d99ca0fba63dc14321b531e60c2862498ef134421c4c4f84e23d22624c02903c9311e27d81a8987b00a41a84c39872601a260bd06303c5304e27b84450352449c08b4b7f865205c25b2c2e506092d7e219835296b7065c02c80ae96af00940f34b53a1f2019a5a8c14316912d360cb8b49819204725a3c04321b52d1637085ea9643437c8974abd81620ef255ac17500620e8a557c39306fa3df47b8843314670ca41a94a279efe280e0cd80ae8e3b04dc031471ba25e3b42196c32f065a180238cc063145244ba38bc3d70c491c5637b84fc8e27011c86d4711825a44ba386c04521b511d607d84748e131564837470780a241b2334c05d0cd1000e001910a8e0b0e4c83547038006410a2aac0590aa91be638c87108dbb1c6436e46a98e2e1c1234cc7170d31195638b86548c5f1c6c31746a58d521a92349c6a90d251bde37c86f68dd31be437446e18df21b8236ac6f90da91bf638687028d771c3435d46ef8e1a1bf2353c6a70ddd1b2e35386ca8ddb1bb4383469d8dda1a72340c6ed0d011a6e384869a8cf31c2433c400b8e3a002a355c71d0d5519f638e867c8bd71c542f546338e2617aa005c633001518be317800a93bf02c40218caa93831834853497f81721002051c07d0145028603e80a09233016c81841ef80b607ba1dbc083076d0eee04183ba8b0f18742c341f580b607d20f8c05b03e107ce02d81f284a70204129424b8102092a126c081049923f6040903484a3020412842f78c420bda25dc61f0975162e30e858a897b187c25e44bf8c3e12fa25cc61f09710dae02e836a823b016408e412380b2048a092c059024901ee02b807a813f01f404f409d80fa0272090c0590241047e02c811e8b1318742c4458d8c3a16322c2c61d0b090bd631082f491e701fc817416b80fe05aa0b4c07f02d105be03f816e8983187c260436d80ba0db203bc3a100ed239600190f68c27182c30948cb8662418245cc0b9209520ce02d902a8e5b000c64b47238006324a38fc00319211c3e0018c8e8d87000c64646c18006322a35ec00319111ac60018c848d5b000c64146858006320232bc00318f516b60018c788aa7000c63b4471800631f21eac003190d0ee60018c948753010c05890da874744dc031436f818605d40ae423f89f60e4c35e423d8a3600aa0b8c05d06dd04a627784f1082212fa03bc00922220024311861d0c420c3485e90bf060e02ac0cb819b00ee44e48a190d3223a062c12a829b002616ec11d81710cae04a411f869e8253002485e90bf0c420c3430e830700ee434c14d85bb015644740098197033644e48a1825502e2195c11d861f025216b20b8c003075231ea094c0090c420c3430e830700ee434c14d85bb047602ac88e80130526450c0cd90bf217a000c88581290cae270203bc61f0c3a01dc59080770d3e0024310830d032e066c00186230bda18748858cc3025e215455e815911e61b0c0c4407780121884186819b060e42fc85e861d02e208f402183b907461ac42dd82a100ed0ee6004862102e20c1c30f85f50bda18741dc800902e208f402190b48747128c68382791a3508f611e868519a108f63118009031618840b883070c3e17d42f6861d074608f41dcc2a1045616ec2a9423d8c4600240c583a30c420c340cb817103360c1c85e861f0c3a0f542be8d2b0e5a16ec284829b077223ec11e88ca877317b42fb8c9b0d5a28b41dc814908e11ab60bb8ca88773187c387823d147228cc26f8a2687470024310830d0336188c1d184a3077232a4396817707be239211fc61f0c3a08fc356861d02b224fc5a6893c8d5b18743108b64847f313c11f85ab188d199e35386c08aa7154c11d85ad847e169c557457b808e41d22aac0450af50f5630f8cf91942)) (q (ReplayFast.packedGroup 6 0x16c0f88021015d353e41380851001353631086249a97133c284423b8c3a16dc11d4d4787620f826a2c4dd0949325604180811929099e0ec82669a87126c30b4d418bfe0b2a69fc6cd0db2114269ec083010217bc2c54d3b81c21fda061c07d00fe030a69cc08300fe132425e4d379a6e39141e08e409a6f0f0c1e28ee09a6b174c2004d338ae607d2698c0ab1a5f0c3418d4d2d89223312693c08300fa008c0078d269a571b5420f4d2989aa0f7a693c35307c1348603e807f1a41349605580831a470c340044d21899e062a3f8c08300fe13143f847f7880611fc21046d78d261b5a3f8c40b097d1e8e01780628f071e8c17f87828fdb1fb42cb85910fed1fb63f6858f0fe134560ec826c9a27344c68a4d1f8d3a191268ec157063d346e26e84a69a333c1c0bb8e729a2f05ec0ba8e4e9a2b3a4c0bd8e489a2705d40bb8e2c935f007c055811d213204923d2c4dd0f49268e0dc81f0918306c410c81f0838326bc4d18343132906fe0df81c10c010d96193836511820eaa688c53306c5073e0fd81ad039d343e07d82d09a1b02cc13080a09a17064c17981688c5718143154d0984be341e0d9824a9a0b34146f082011eb1341610981fd04223722681c3c3078238ba326c64d06bd34067758eed0a5e3b3a2d8c37d0b620d8a67fc37d06c533f6028810c99f7153c0fa4087a262021a67cc58720e133de06080c51c4533d606b90aa99e70a64049826a99e30644068812499df116c1b64ced85e6092a675c0b3014133a626a809b031d1cfe39f831e99cf127430d4ce58a0e142c26683fe8e7f1cfc2864ce38f36336a670c40308f6108266dc40319b5337637b872a99b711ec88f84210da21c9a66cc4cf0a0d335e07b82cc99ab17cc1664cd389961892668c4cb086d0446065816882170444008810a999f187c666c4c90c49332e20584369993125c65f4cc786620daa1abc05306a10d3e1a7801506ad33163068616998717c430b4cbf898a102c21c4cbd856a0be265cc4030d9e107a65bc40b087932d630f8624996718743124ca9856a0b3a653c2a10bb9329612382f89943131c1d884b8991b13246464c9f8d9e137c648c6f309f932360b284ba96a32d44644c4051903426c3734c7f85420c7a63dc29b063d31e614d831c989f091c2c34c47848e0bd2609c2b505e90bb615982ec96cb040c1684b5f85260c625a8c40509512ad603e818a917f131c25f4753834e3234043468d809e027a343c7a9219e0cac82945b18b62019a324d0df0c91196628a85848cab133c0c74651806a0ddc1b0864d8b62019231fc043013d18be0c880d102d112ce25988f2867f089c8a641a9810e32340d4430581ae0ad40b4403d816e012401e425b823a049422e8150847b07840f182b70599039e0b490d501b212e2005cc4f0016039c11e8c888483014c5af423d824e02dc09a870d1d4505e628e823c82b7134c31240e784f2002c073813b1b81055619a83330c01039e627800b024e02dc386800b026a3a82061c4d3031500f611583bc801700f4627825b001632841008155018639b401780630c7e192c64040c381863a8c68a8c7901cd0556782817301ce05dc73640e781863a8c1008f051a2a02cc63f90e3013a027c7958255035a00cc64e863d0c7e437c33e912f039e3b5c15f80c9035e043a061cf05040200c4031863d21be44bc76b8197067e2ad2005c25b007a313c6e88ca11922374405b80571e0a039c736800b01860a9c0bb826d008e15ec0aa85550292193476b8fa7018a44bc60990df1f5219cc39f8b6482ab011c7828e6d02ee1a1a061cf051cda002c05b830f02ee069c33b86550d1a44bc76b8555117e3a8c63d8f2a801702dc112822b1e563eac0058ed7060a00e40d680c3058a05e463d86510cb2056c31786810c9e0c840e980890a4a0efc7cd804906a1002e1128f2b007206b41158fab018a44bc32e86630016433419081eb0a5214c41b58f9e81cf039c3a98dd081cf3c1464f8dd11a2a32947958043016e05540cb8b51188e030c07382410ca12d460ba8b511d4505566e88d15194a3cac0d6804300fa02dc02b8ed7018a44bc32e86630ca643340f582810a523eb4057819b1f5205540738c131d463e9c0a490da82ab374405b8155052e16f264fcdd11a2a010c05b8293193e2d8a648c1f91921328612d8ca100790c161828ea2994309fc7ca4c9182ae3caa63dc0c301cd311e63d8ea296cb311c7d242fd81760bf25a3c02f07120f1c032913101112abe0cc811c944f065c18549ad899e189245fc225008e1554343c1870d1222fa33fc011195519d60578635801e0ef21b7c00f21b50cfe187830a860b011463d425b84f200f211cc2db0d3619fa0e8c5d5055505560b98b63013a012c0ba8d72807b313c7808f49007a37040aa8e61005e05dc0e8827d1f0608e405d8f7b060a096c8994305872a0e241be8f811ed23dc419482438a7e0daa11cc27d1f0600bc121830483a305dc017830f0746069c0fb86770cea085c10590f90c9618d47c08f1f00ca021c12a827d04723e0c1b785d51d420aac0e880bb1ef50c16031806503ee0abc2ea85d71f020e547bd42438c7e192c12d8086848309045a341d180a20e245578f6882ab00f46e08d03189e02cc0aa820b1e3e438c0268ca082bb17642004155989e02cc03e803d1b823c046818f4902aa) (ReplayFast.packedGroup 6 0x1dc361475f9c160f146b347598eb20e4c1ca900c8eb3400c1cb90068e9b0dd46fa474182f605d47264423a1be04520aec7850e82057421185750de33df43c844238de2108c3a6875f09361d6437884230ebe125424d87850e82057402e805b00ae007400687910f161e3c1f6879d0ade1e5c3c9835306b60d147c98df08ebf1d3439c47598f0a1d04378847902ba1ccc3b1875f092a1db43b287610ece1d3e1a284031e9242823a6c7810e930b643ac47418e9a1e12211c7890de2057402e80570846123c24d87490e7a0f9c3a7874109a21d342b78f051ef51d360ae86151b1a3ba2211c15d084618546c68ee90f09108e3c487390f121d3406e815d0de239b4211801d001a0d4c056805d00ae12543b7856f0f721f343f783e7068a1f0435e8625098e13b46fc837d1fd11dbe37884950f121d3406e8e6d084611e43b787b30fd61f4c73087c88edf39b43b887b918f6167c3b747718e9a1bc424a80dd02ba39b400e800d06a6017402b801b0ee61f2c3e287cd06b615d463d875f03c61dc40e48f33071236a23b9c6f108f21fd41a284270d9a1b6463d87750b3e1dcc20190a08eeb167c3ba44238de211e43a487b10f8e1f8c3f38495068a15bc3e887e50806428484184229cdb057473685970fc539b61f68e6c8feb1f9c3fa87d71cc3100c850908319c11d3602c80570e9a052c3c4815d1f061ccc1008e609f2708047b34f838aea1d3c39e4e6182ba017402d801d001a1cf41be838906a63d9a3a6c78900b2015c3a6814b0e791d363c4815d00ba016c02b801d001a39843a1874f0aea15bc399874d06a61d2c1a28df11b7a07f42998ddb0baa37f2730c6f1092a39840568057003a003427883531bf139860ae80ad00ba015c1b884f11c0935be02e8d6f06fa0e247544d6f80ba015c6b883711add1ed602c80571d9d1e263c286f10f6a123c730815d00ba015c3c883e707da1e3c3ce87890ade13443cb835b1ef71b0431247b58f6a3dea3b6c5730ade1db27bec3ed0f393dee00e800d06a61e2c3c9805900ae1e141a28f2b825e36123dac15d0f0a0e2400e800d06a604c402e80590f6a3b7277cc01d001a0d4a730ce610f093ba602e80571da640441ca8e049cc3057402b86151b1a3984769c37d06f6386a730c05d00b2015c70281311dd11d6e30686148e9f1d241f6874e8de31bc40ae805d00ae1d6c70b900b0f6b0df43c2476d8eba0fb43b646f180ba016473086f10ec61d6c237876109021d72378c15d0eb6185c02c805d08de182c30d85750b7a1e3c3788ef907261ee43da85ab0f7539860ae805d00b601643ad846f1ef63cac7bb8e611da53dee02c805d08de015c1008e050de20de43d6465186461942204c60d08113cae02e805b00ae0de41c98dbe8813017402c840908e53636056860d09e11bc602e805900ae385c6c684471c090576378805d00b2015c3ad846f02ba385c6c68e05088e1e3a0aec6f102ba185a77cc05d00b2408c80984471df1398622387ac82bb1bc43ad860b0c3605743ac85751ef61e5a0aec0a700b608041088f8702ba3d5a3adc0ad198a13c2378c6f11cc21d6a767c13b026a04bc6b44e61815a39842774ea18c3e029c7504e618c3e029c7508ed69a6b10c4312475b8eb6015c39186f1014e3cac02c80571a691d6e3788127093e183430a8e61014e3b5c20085d90aea0c7c3ad820100b2015c751c12f1b19398602d805900ae371c0988ed29bc7378c7c68f770a5a3e3a6f1cde3202214bc8094de38a6214cc8124d359de204c470846f18de2125439c46f19cc21bc4056805d00b6015c2788f7b0aea34d47c38dc71eee17647ab82111d9d34d63788e61015a13c47bd85750a52156423c8f7d1a6a17647c18ea31bc6126c3994f838a5211e4782849b1bc53df602e80571c2240141008ece9ef714a4053805d00b610042de8f87200a14cc8104e618de239843a6856f1da1398637880a7093612547bd84011cc13dee2b787968de31ce424a849b08f2421c37887969ebf18b438ac7150e553d4e0b281888eaf097c15347558eaa1d5a7a4d083083d3cae0d783fc9e0f13143124f058e9a1cf41ad87449e03042416847798e721d6416b87788eb71d8c0d2875a9daf016402b813b025e3622768c74f0b2e1d2a378c7850f221e3c378878a9d9f1d841ad875c9d43422c1fe4de3803a00341a980571d42378c3e587eb0ece0d140fe82011bb5378e02b8ecf0a660d6c3b081fd0402378a767cea30ec21d7c3b28403068a42841cc86bb0dbd3a8e02e805703fa08046ee4ea180ba015c3ae87b503fa08046f185331bb93a4e3dc8e6d8b2e1eca5a2c609168a4282378c403214213f436c86f09cc3015c00e800d0f0a1e3c3c58e611cda0d6c3cb85730eb21e4c1a98201068a37d2736c78b0f0a017400e800d0f260d4c1a28fe49cc31e1402e805b00ae00740068f731b860ddc1a98f6a9a6b029c69a44af895e0ed2727c22b00f51ace32186b306fa0d7c00280649c9316042c185509c8b13240c74e4189a610da5a9cb530d8d378602480789ba30cac1da4d73837a07ba0b0c4a302c1355619c86009aa7033400982b7020d246e05380a50656014c015483d8b2616445f1477d8efa20f440380e3123520f606f80e511011df641e88d701c22a1a3abc72f0e86039439b47558efa1d5407187568efb038406f877c9aa3)))) (q (q (q (ReplayFast.packedGroup 6 0xa8418c4b718dee1b8436a86070806137c5b8509b892a183430c44b7896e1802845c0e3100523362ca88cc98c7318c8174a99a1020c7a4f4c9e90b3e2a62282c3f50a09420e1fa85daa06b164481a5075839a27ca837c3e520db168c2ed505f809a028a824c5f30c29355619b8d54a07715d430a50358b2a279a817ceb317c3402450ccbe10b3e167450c4be1948a16845f0502189861892804c5930b22165450a4ec9809a027a212c6ff0e021a4c36a82c70bd21092763c0b5013d3ace75982450b22167457b4eb3966609142c98af29a8b15bc5e74c89852e178a5f4c34720f50f462c98591150109161228c63191235341e8826b04da0a5c5f4830b0326433c0da8b7c97d30bd415d8be903c93226310829b20da09aa631c4c71a99313630585569863068c0cf88989837183c2ab4c0589a235325fdc4e10949218e431890497db137c6074be9802a433a122ccb5048a24b25e9c6e519212e0e013801502192df600a81e496ef0a4c1374a7d97a6165c5e3493f882600aa122c939048924f6374872b0c5124e626a8d4c848b091465a892d84a600a486746e3a0521b8c6704923890e245e6448b76921318142d5862891b7164454d441d85260c7a19cc0bb055d091665a90cf004e0054087832b067209142dd862120e2189426683d107962e0c20e8b7d179e24f453e88db1782316c62a8bfb125a318c63085650b56039476448db92121854306893f11b62fb449181a3122e402449c493f834624fa5e7c60b0aa12df68678027002a043c19585bb0ae624f453e890916fa2f0462d8c5517f624b46318c61068a16ac0728eb296fb417c46d81a3180924f68178c312076164481a858f188631a449a84dd0b5e039476348db98da2f4c6058c4d127a422a20ecb83219e009c00a810f06560e8446d902f083a40d246dd0cf002a009c087832b16fa236a5c6c30b05ed24f649e80e518152e2e169897c9707433c00e831f05321fe4181831a96f7169c2d78bce954f182c0f78556954b169c2d78c5c953f137426f8be8952b12248244a91823a11da53ecaa5154e2a7c5488a9514fa16ac26e83ed20412dde2028d4496e3107c227837109f92d4601582bd0ecf105430047098e121d9a45ecd450dc6107a29ec4e11835091665a853d048a0984837829716e2433c0138015021e0cac5be88bd0b220b4c4ba48bd8b222b3220ec41d0b222c9c0d182d3117910765bb841d0b2224145bd8b8b16a2039426e81771c712df648482d312f12dc646d8a758b22299a122c621048a32d4867801516e1236e46d8a7503462a525b8c62516e20f440f2826e96ef16445c04b5181ca16445a88b7a96e341d4841490992122e0c5c48b8d16ee2df45b880e5211713741a28eaea10715d42f1507587961892837c3f50d0d14f6310829b219e0cdc19c8d4d0796177c2f18c7905de180429e85bea0db0f4431250699f4e053a761c35b0a692d5617f8b54986316448344c2b81ca338260ec34520f91d663ac8bd29247248c6178c1d186230ac5da80e50b560fb4761506ba0c2155a834c58f18e1417e637859718e924be4948597125d218e0d08862a08706e41294c05a086165c4994bed975230148048beca09b032c0875049890e11ec434500987da4022821c58f0b2224d265ac4c7196940ee2c7859118ad40d62c785911801107627d841d09ee3fd220ec41d09ee3afa817d02f1532163c54d502f8b2e1644552425b8332096a5e6c0b90e191dbe1f28bcc8e9b0e0c3a6476d8eda1dba6a3c4c71a8d073e01981ce867f02ec19f4f9b899240ba736c0551f351f360ca8e6c8f6306543e64037806e1ec2693c4cd1a4d19a605b8668a063187c310816f004e187486a90cf03260022691c6210c3a02b400e861f219e348a727c53b1c9d10262478408957b010c55e44b3832a12ca692c6211a4940be0b284bca057038c3fb50258c0e18a2809c573210d3eb6012801103c91c760d881f0806304c406081150062080483386430e393eae15a82f69f53086485c4fa78246323c0a84d778b0216e25f3c19b09dd20f641e8be70b32165c5f04be7907a31b42ce8be6907b163c41e4d698276362c0958d768273132c21c4133827604cc09c8d689f4b02ec2854bcd86fa1ee212bc75904ae2f423acc5ab0b4e2f32384c7590e113e8e17c825f20f11d9e3ac8e130e0a38623acc7670eb13e7e1a383451325021e01780869dd304bc06281771dd118fe058863e9f37089c12f8f958366078a7c9c19502213e0e28c802a864b0c941e083a48ea705dc12c80390ea53df617c830c9ef706e41264087810e018a7a4c13b00c53ba618891289cdb12d42774e618a360ebc2c24e51836207d2727c5ef0bea17ec1108e4d837a07c26c6c04f01391fd602490da8fdf02dc72747eb80f2005483047e789aa063a3bac0590eea0ddc1be8ee08fcb134421e47e386e238423e8c405083d1f3625a816a8f97140c31247c982f605d472847c78896045a3e2c34508fa3f9a3dcc7b907120e3c80347b99fca0e547f547b3850209e47d147b182f602223c4c05d00ae1e246f88e01070e381a3c4c74d1bf60dc4709477580b2015c6c2877386e236223a6c37b0e991dc62ff85f308ed0dfe1bf838b1be11dbe3b78fe7072e3faa3b7c38d071e40323b6c37707060e047fd476787020df41c1901c8ecb381c1b98dfa8ec7) (ReplayFast.packedGroup 6 0x166c2cb8a0aa32f02a41ff519581aa0492797c0111e5d464e0ca8168a3230664091472f8f6a1cba8c7c2711c513cbe0138350925702dc18f47dd8fba0452483c0b900f520264958809034a241a753cea71e5d245648a856512753a9e75387ff1ce1409627b9024a31b06e40f74a2d819228b408e47ff858a04d40bd87fea31701140864c85824604840548c84a3130ea41165187876222fa8bfc0c9024145e60cb8122a09303fc168435580aa0d540f34ccda0920b2a497ca41005603b416649039176240c63f892e93231bf43944653876612e2324c99114de0b4c56a41df95b22b7456d86e315bd03a60ef90950495030603980c10cba194c074435f864e0d7a01bc0370c9201ca3ebc0b90a020ff23bfc5810b751ae636786b88ec31e440ae917722e645c430a918702ba1f3c3c8877f22fe33348bc82d70ec23a842ba91890fad33366918019001a33328c3c7b5230d45c63c8917102b946261f68ed6a30f05748c2917f230e348c00c800d0f9e333624d8ccd021d461e8c2805900ae052a8c2c79122f205728c1c4df02b946060178718a2ff45cc30b42ed8b0e08dc176517d82b244b28bdc403089d1f661bb8ff68f9f1e443ec84df09ba1f3a8bcc75109be1d128bbc7ad09be1eea8b9c60d22e545d66918624a2e71e440ae878f22e3137c3d0516f81ca109a8b4c19b1a9a0c32665c60d22d12e2e04d8b8a81f3134c07c492d8b0224b2610c4c519951a2612f86888d670e24610464d825a1acc1be9067195e001c000864ca2db0a5c0ec8234a2d70a640575169892218628b3c1d90595459615c82cca2c7126409c516183b241928aec5bf0bb5456e129826c91fb161c47e8556956b01fc55a499b8eda37dc4cd8e18816302c4050515986220c547d951558a9a18028a9c2ff108133f60c7818b019633f28a8c0a707f944260c7818b01e24542316d1090d6117962f2862c8ecf183c3b3515180fe00aa8a7c07f01020be22f0c5bf0bc144fe041913ea29b03dc0c747cd89de1f348a5c19b05ed452617f82eaa28f1ac48848008a15b1894856818a825304a425e514381520ff2128c1b304a103460c880d1023945060c990aaa27f0cac0154d49805200946a4913d96c2002289dc337076944e62ff82cca26f02a4279513395921374565499b86ea380a4cac99519b6266a898c2ff155944a65208cd68cb7196c4b3512781aa1802892d0111da6407a5f8c24b0b152a7e078802a94830adc15c802a947306640a7446388c611643004a31948228e426d8a308fd3363c2258e068fc32a7c5f847d98fd21f8426d87d8a247101c27090a0a24305240c34d29813634a285ec0f705a12ace17f8ab297e32fac2708bf0952b42f444784e11111120e54a8482a23b225c88ac4db111926d626f84dd1369444e18a83111f69443e25183649a0b341410b8213040636e2886ceb312ad442e06680cf0c012e2e26a83e09323258c5c58990a20f187481b505989ba42ca343c68720b136167708d8506fa3b72882c473155e11b287fc0a9061543f62f98616a1a708cc389822e982b10142018c149e6f434c1654e7d9cfa3cda87dc6070bd218a287bc6bf0d8943ce30384e1080e445431450ef893a185a873c4cf1a99439630786011f07145c7c150dd869610f286cc05506a2435e01481e28bd31ddc22844a78bd2129a33dc6cb0cf54356367887ca1a707540ed802a92ab07344aa50c7868e0d145cf4d69868e0d145cb47e7891e186204bc0970fcd2a965528d6918c925564aa89ea948b29142c785950b22291a861c4dd09be305285fc60714c103e607c849b087134ce1168d33046942f626e84df110d3ace75982d505a6204269fc93917c12e8e0c4818b00960432246c4031a7d120e2468ba30906219a245c48b176211fc4364a1981aa048243ec6f30e4a2862245c47d09162222246c481091a21f283ec487193e41f285bc6150c36183424f50b386820f9c24390930fa1286630384df143135a62d28c5e9a37101468d4133826635a2858c40107c541be1f583ed14ed15462dd8550a0af0ad408182cc97a70fac5e9502f81660aaa27bc4f709f63f72812cfdb09f23f8215ec2bb057a00aa804c07f00fa0632759c84305ae259a695c84f05aa2b2a631c49b0c352f4e26d8bd320512fee27090248953054c2544bed880e2fea5ecc495178f15cc82b48bd880a22f2528c44f0dba1b9a522ca510b36165c5224a5198da167c5284a5389963532468cff5200a0ddc7084245848a234460287a8947b2cbc26d8b18946f13745f6494d839a072c4a64a1f809602cc04e493389c23062468c245098a35321e8c4c508160154028843c848b0f44583824507a2165450f4245848a0f442c9859117b11bfe69586fe919b060c13643d198c623341e88eb311a224e43d448d191a2167c4994a198c5241bc27e4a0d890e0d1420f48cd87a23acc80489390b2223324f4c5af0c0a18a21e8ceb307a2318c4f480e514a6286451a8a370b3e0e845064a3798aa31041d08923178d283651b8a3d12462832529cc6f0b3e294a51ac4cd1a990f46817824507a2318c31090b1206603942c883a10b2a28d451d8923141542c681782450b22165452450358c1a1802282c4cd0a090f461e8824520691bb62258e388d6b1bb435a495583962552761c4df0c51144e28985af1d85287e2c88a1ea14f)) (q (ReplayFast.packedGroup 6 0x262c0cf88ba88cf206c40981a30ff5030606b8168808301043c4860d0be241742789143032a461a020c61b0c3a1a3423380410bb616d42d184d90eb613c4275819b20fe3c1c23c872f0182181431487250d9e1ee45d28bb10e0a41ea3dcc6050c521c9436787b906362db45b48b6f17d22daa3dcc6050c521c940d187b881832e9c0608b9b068e2f123dcc7b9199e244a3dcc8190f72333c48547b988061ee240ccccf12191ee6367841f068e2b5a397cba10b3a2f2a382cd691779119e2338195235e187434644678c3a1a34233861d0c4a10bc3ad849e81832efc5d98bd1174e010e20190d5083d01062f1872f0c36010c0608041016e012405790db032a119e8f291088083186c021861d0082013e21786248083176c2da804f0082119c1bd83830e0a066c6f48043104609fc6e147058eb6186c30e870488cf1cbc2ed85e30b6a013c020861b00860304233837d0f7237bc50182a521fd1ee62ed85b5009e0104233837d04f609fc6eb88331b91119e709861b00860304397861d0c2a17c4306846701521c16278868d89fe1892233c13b015e280c0cc81951fbe3bcc78984670622031465d87dd02e613d4346918709d5010e2ed85b5009e0104021874d01623fdc1bb8e1281630df41b88dfa8087178c2ed85b5009e010430d872f016e18540218d3d21b60ef40578a032212051c14b819520fe028405840438bc602dc0078043015e280c0cc8195016302c423383711dc63f4473f8ee91e19119e7898fdf1de63ba474440b186ea0dec7e58ee11e163ba473d404f99de0db423386188083176c2da80b100821c2470387b9009e127424d8495104613c47bc819b04fe3f62027c0b10e5e176c2f180410e12381c3dc80c1200e1c142da85a309b2013c05782a3155e208c30a8f790c1a04ec1008818955f125c24784f08183003c0118e9706a5013e05880411c0e1ee40548199033606547758f11018a04b47ec8ee906223a1465d8843009e05cc63c809c808302c480385e30e5e02dc02083a900f6436c74282a1001e004484e80af155e3f640ca8eeb1dd23c42020c15700823fac30a861b0c1a442424e84f1032a4792020c1271e7e0e14020900d028e052477586151d7617cc16282cf01820d1453340b18bc61cbc3c39009016e02bc5018199032a3a9c78791e520fe3c2455e82970161479630a861b0be2126c8c3834e9e133c248f3838723ca3f228f3d1e71fa53c3e884861a9d4f02dc0ab90db008a012430a85f3059e0ea47538f099e1e0e1c7844ea7830e3a9c8f2838723cf3b9c7748e82a3cb39dc7748edca213127424a84eaa013176c2da861d0e12442470083871be2402431251af8eb613c2804c42f09fe208c6df900917ce09fc6f351098bb616d430e87b9072a189421784ff10463dcc8048be704fe3f4a804c4c7069d208e0fa881f802600a41a94819903e205c40c88230c0a100c314877721413a6e708838320091e26280861a8e5f18543c4861d20661e2430e861b0f9617bc00e8e9b076a162c3c48ccb001a178c686860b015a017400c800d092e127465991af099e04243da872f1e0a1d0274dc7890fab1874810478980ba0074006879102ba1854305860d1d3645dc8a883510f121ee43ea844b0ee91f563ea87bd07ce1f4c1a1855d1fed3a6e0ae84d90be2183465087ce9a2b040c26990088fe301f40408d148f931f2474d40178fe2005c03e8023003e003c0108109021a132488443df810601f41ef41298c3e02ac041807f0251478e65e8d30a3c3020c0408c7f063e0a4c6988d3f192e16228efc55907061ee28eec7cb0bc53a5e05587f1092e123c27647958a6238223a0c7411d2d1e1e2ac86150c161e543cc855d0f0d335666a861486df02941b745259c4a149471751db89e2130c25f4635814a18d28ecc0830102162a8ebcdb70afa372a875c26d055932f6040807f197907fe87581ff02c1464e0ec90bc82ff09b40bf87f8917f009c20b88bf232612e28eac26d0166027a8e9d065212a01448dd51d18aae232c2c251cf9622165c58b51cd984e167c51751cb964e47262cb8b2ca38f166c4fc51c58b3e27828e1c293157931261308b62952713e40d549e58b2e299a41dc59d107525764ae8a93039227924e2c05518920d4a4a6c94d1476071c4e251c18b2e220a8dfc22b063d44760fa822c952b2a5488e889ea37b14542c351bb848e09240f151b989a232ca8dbc29504dd46d66b98556837707bc0dd82ca9f2722fc7c984b89e7336b41c08f38987b004c61e51b3856e0b2a7cdc3b11f35452e0ca914a9e0f187c78345e98806181c88f84df08f617a28d8c499087d46be26184cf02d502c602180b0a27b44f41958008a35b014c21b51aba0f642162019084896f188425b82f89aef17546bb4f5989a610f2723c5b50cb105ee0bd81751c8d3cb67968213041a080c78c4f2d9e5a07e41038f589e5b3cb40fe8f26a353134421f51a78aea186a5aacb7916aa30ca725c17502f6392a74bce971c613a467488e269d3738dc0bb8e9a9d2b05dc74a4e9782ee3a5a748c1771d2146968d28a67038e27e28d2c1cb039227823dbc57d0f6d40c60199030842b08540344d8b8066019209fc12f027604fc6c551a3804a041a073c19305e6039a8d0c54103e1467e250816aa33b06fc12550318412018a238d03108e1466e0178064a333) (ReplayFast.packedGroup 6 0x111408b8e270c86327471281171c4e09e4139833e8ad7045c13f8e26867f38a4715825f067d151e2eb840087df045c713820507de38c41c1827f1c5a11142b58457945201a21f7c13b07dd11160cb881a87df045c7138205015a02ac64c82811c7a0fbc71b844522be32740318e2f1c4a00b464183292082183c22b85470c0209cc15e82791c5634247144445822e389c31e90df04fe38b40cb81930f8d0fbe08b8e27040a0fbc71c839700d218f486f827f1c5a065c0c98e21088a2efa0dfc1bf04a50fbe08b8e2703db066c0e8c27f1c59045e08b81d103da355c10f812f1c5638840cb866a83db04ec08bc1d10ce638ac110821f1c76355c08b88b10c6e38b471c86430cf20c440d5852b09ea38d408c85d707de38f208cc0a90801045e0f690df03a2065c0c9856b1c4233dc7188119022e38f43578cfa8f8f388467b81148e2332042a7868b84ee38f2339c1ed21be09dc71e82711c522464718856b0cd709d4716456b832e064c0cd8e2119ee1f1c71c41ed83a218f4339868b0c6e355c10f8e2b062a06ac27a81ed0a9b20cc8c741ed8ad607441118e3b043e38ac18a82771c7a14a40f6854f0a9a38c43358275052209c471682551c52065c0c9819b049a39247108e231c7215e4719844b221d19ae05485c10b9e33ba31bc1d10c6e38ec110821d1c5640c4712463783a215ac31b8e2b043219ac712463783a2085481883831c4a38c4728854f023238f2189c19703261c4471041d183a2065c716918d04f638a20e8c6371c42355c2b5812d122638f40f781b11c4a00cc031863d21be32bc716831304ea0742657c1930d5e2efe67b81169227355c48980331c4a09dc7d48e2a922704ec2b587191c460a0c0c98e2c8c6f02a431b46b58d6a38ea2b5c1f703de004c05483bd1aae07bc0d8856a916306640cd83131c41074671d81d11c55206e0988e208a4b112c1b1411982320fbe13b852507dd0746054854110360742189cd57042e149471e8d5706263894019871900c6388c31e819521be38e445884410896244c71847118e22388a189c1131c5a3ea4715831702960c4c42145259aae0a0c13b8e2d1c56065c0c9819b1c4233dc71c812d1f523894019820f00c618f486f8caf0f8e1104718814b190638bc292838f10dd1bb65df8e208d5f06e471481b11c4a008400d86af0a9e32ec3768e308d5f06e471481b11c4a11040148021003605c4718844b088e38e471b8a030336190435780bc977f06e471481b11c4a11040148021003609f471e8b6b140638e42258e310a9e05c25b5c27d1c7a09c47158cbb0c812a4e5018e388f63065c092469d843e4632338c1ef004a04822b5c20b1c4914ae09d8a928a4315042de444d8b8e17241f7ce3b044238aa08cc21f16d5031e06385290a6614c471e8e3b07de04647194449816e0b861398e2a823309e471482731aee38aa063c1ad025e015c0f5868320ce031c08c8115062a112c67b8e2b1c7201fc05b8a02834f06b414081eb1c7a09cc5df8e2a82fb04bc13f8e27062205f4331869d05c105f608c8115089633dc71c807f032a09d471580b71961031e09790670cf2046408a912f034e112c2268449017e001c0638cf702e638e43d8817d1c6619c41f786f91c7614ac29085cb06f615aa6b4d03d002a0ef2677c4011c6932ee05480a51976355c46f8cee9977150471d820f197633be1388e2a997702ec71a80a9006614a464c8cbb1c620df42d880670882190c33c827b04fa38b471e85490a9a33bc710812d089638e484e84f1061e13d40d54cef824a034c8934cbb8a9e09f471e464184f2389c3208e31190332040fa4641816e355c09680bb1c6a02a41be864d0896362c2208e390c8e1b2c13e8e3d0b7a170432084f0990300a41b54be9824e04b408e8e2097cf24644198e310a5215041b18bd1870638ea5e5c19b0b02476c2794bbf8a5214c42de85d51c75237e02b88de969713e45d846bf84e609e47158b4b1c511abe28084f08887438471943f1a0c20db400a8bc707790fbe5df8bb3088638e401e8d031c5e02dc115832717960d8435790ed0d7e1b1c19283ef07e2128427a85c1055e2f9c18d4bcb87ca0e8401e83dd1a0602dc115852920960ef44c98e25002607e40f88e26888700f468184f907de1b1c876835f0896110c7108e37028e1fba5e2c5bd1c792efe1b88e2f007a2ece7158ba784e209cc13b8e291c4e38f40dc822323410d9622583648ddb280c37646b58fde38aa2b5c56b06c10fce2e783f28ad71ad42b54b6f88ba13c25b6c7f91c512dae13b8e2a96d338ec3c380ae96a72f1c1b5408f811e063a557caaf1bee0df47f94aaf86e20ddc70749e380a204224d1c831118f168443b482b8b3a20aa0d4c177007213e40d448c5959a0bfc55c482d959e0bfc55d445f88be115c30047898f122162412c825105a231c07188c4905b037c07089e2904b20b43fe80e51049244e2a7836c878b244c75e83c51c69244e1e383c11c6524365a983f0916304b408c46c589f60de41f943a787820fc42be86c50d7e0e9a411c20100d1203e029810e87e30f041f847fb901e205c07287fa9037268c136481986560d4a409c8131e4e085c6d04813841608346e447b985f2064c17a4789a2a6210a233c68d08cd01060208614894b101464084a48e0b0bfc55b468d8d1a06940d088b08d1b))) (q (q (ReplayFast.packedGroup 6 0x1e1c1b040c783d6069a038c071022e38d2038c1f703d638ec3c3805704e6389c18a80c71c4204bc3888e3102fa086c10f8e2d09f201c4549421f84e6389c0638e21025e0c540fb81eb1c761e1c02b837b02fa38b410d84f91c72280c10f8c7f10c1086e1bd81ab0cf60fca063c0bf00ea04741398e27062a086c71281eb1c76173c0fb8127028e38dc1c880c71c621b1436386c90d321aa431c82e30ada073414840c7818e38e41e2868a83d72e9c0f58e2a86c301d446f433f817e01d40924205800e01d41b08205067d0d8603a80071961096e10b820b1c7638942a088c0800f04ec4608e25006602ec71a805f017e07cc41981f70442001c71480631c7638f43208647072a113471086cb22ae096c71c413d806604f2193c3350b090b966638584854715046a8426384c60a8c71d42e184f238a2151c5d30a420b8471342639c76174c64c824d817607fe312816187fe133420041158402389a06dc54302e1036686783b7098e12ea06ac4a1219d02fe0128c9901b607fc71e81f5017e388406980d502c102fe00f801900ea03640ff8e3d004a036c0fa80af0a8238ec2da81ef049a38c405f8263043e355c0988114843f087c05c80711c5638d409785cf06f621ca131c01f003201d406c81ff1c7a009406d81f5015e150471d8529049a38c401380110cca419c35b864304c60dec1b0852506c60c9c1918e39088238cc71784f3096212d48c3835084c738d405d80b91c56355c09683830429093606d824d1c7a07fe14181ff1c5909360128cfa83ff007c00c8075015e036c01282771c5607bc14f90fe81b3036c00c801f004a01d406c8e3d04fa09dc7148e2b1ef607bc14a80ae81b3036c00c801f004a01d405780d904a638a41388e2b03fe32ec11fcfa91c4907fe2dc82a303e1036600f801901b6009c0088c99057a03642df81618a92455206cc02705ca036c05f807501aa106406c84151c42433c7118e330b7e14a42a78e3103fe13cc71c40db8032007c01280751c4e0a0413982791c7a38ac71480db049a19842dd40db9c4e09e4714827f1c5a08fc1798027003e006400882bd050238f40128075193215fc0b08e3904c610545a8846b01b5098e5e5841909e5058671382791c520a0471e85811c6615e413f8e2d047e0bcc71182e50032019c71a80bf004e13e425181610cde199c35383ab09c60c9c22090611c6108fe71382731c5601d400f827f1c5a006405782791c52009412582990611019e03a86be800f00cc0fb8075044238ec3c3839500ce32c431e864305460a7c50290df0cf204ec11f8e21022a001c13185bc847f04ec03a90ff1c5a0c44295823f035638e471b84f516dd09ee13d8e290c7a2814003827f04ea389c715869d1aae20cc131c5290a9e098c7184001800a000401981151c4a199446086b70a52098c718854f050638f21e2ce3709f60f941e28e2b09b2142c1f08cc70a9e18da1f0c3e51c6609cc713854f06d60ca471783dd1a060e145cb43c580ea237c00787870cd238ea19fc7871c7504f609e806483db01d429481ed1c4e08161108d5083db14a42998bc483d701d4115863511bd074603a80ae834f015c03a8b68822f02e402b807516d202e402b8075174e38ac1158674818f031c08b8e3b002a19a45d94117818e0cc41948e2f004601d408b8e3507ba0f141c3886511be015c715821304ea264c71680711405045e0638331065201d405c8117034e388423483f0834f031c19480750662045c05c801521b6044c0a6411788b614043eb84ed098e0f82063c36b022e389c2a785451c7a38ec3c3807504ee031a08bc36b022e0cfc71d411780ea1e1c13980c791be38aa03ac1171c4e07b42228d57040a01d471a81171c4e02a4063812721b60124717838704e61ad2063c1171c4e069c08b8e2703a2045c71384451aae09cc71581571c4a06b471180751c6a13e40638e31225e07e43318665219a1a9c0f5852906da331c2208e330946138a222c20500ea38d40638e31022e389c1c483951c5e38ec820833f8a7e0c4e1408e3c840b01d471a833f040a355c2b58e2d032e3884097819b1c7213e40c98cf71c46045c713912f0fba198c18a90cd1c56055c71281ad03f207aa102c1171c4e111471d820504fe0c4a222c0751c6a031c71881171c4e115c71e853f208238bc13f827904e638b47148e2b033611146bb8e390d660f1427c8c7c88af045c1408e26867f14a419f43ef8366097c126433f818e38c403a8e35022e389c1b58cc706520ccc71983dd1a0609fc71681930336388c2608e3909462e52189ce2d088a115c18940c7822e389c0d381171c4e031c22581ed83da38e2063c1171c4e09cc715856b1c5a01d471a864d1aae045c71381571c4a07e40634075822e389c1f78e3b0406045c7138075034f1abc710407580ea0cfc6ab86830cd638ac1f78e3b022e389c0548113029a15ec71281ad03d619cc00a90da80eb1a0c3358e2b07de38ec19f8d57022e389c05481571c4a06b40f581a7050214a43398e311c7a00541b685d700ea1002341c1171c4e1a0c83387c71c4204bc8978e2303a3064c0e847c7822e389c357c19703a119ce2948531207a38c2335c1170c6f09cc71343ef822e389c64c82e1015217642009033232d0cfe2b58e2d032e064c2228e211c460cfc833912e867f0fbc71d856b1c5a) (ReplayFast.packedGroup 6 0x16c63038ec281630dec058457f875a22fa241c4cb0905151e05d854684131334104456d84c240ba2b5c1490e19153e26890dc8a9b01f45b345498c3a26b22a0c29b04d1050e0a18a2c83230644864452b8c1641aa292c2bf12a914861948333087913ee5d78bbb09be2ee2276c051213d019e1328066864b0f0427c832521ee2d3a271c4cd0a1907b60ca80cb030207b205ec0bd155e0e041bc83731be902f605e84e3071a0e1470044e39fca0e4c6f840bd817a3f9a11fc5ef0bfa17d411f44b589be3d7a258c60d0fcd12ae14f831e894f056468d448b868a46aa241c497087111ae267873f063511a626683f50a1902f605e900287a3187c20583d1182d11961d88f9308320424029804b1a8d11662de858488af120c2458ba510fe12145f5444d88e6032488241c38492070a224c2b3058d11160c9830a888743f41654423892e186a20ac41119410fce17f911e87e345140f0421582f2162a107c215041d0f868638bab06862f6a1e2c18b031e4304312412d825a0e8a1e1c55d06b640421d5c2970bb90bae35086e5094e0baa0b4c16902de065425c43a59bea0f0c6f943639a6e3b7a143c2870382269a1b0c84505b22b0201dc02f007200ec6d3435f82aa418219fc013004a0422189ca7b05c329dc1a38a7883830704143834113390a8e0298c86850f3e7c0e0427b87c6131c86783dc84ef033c49f4271819605aa131c04b1d8d096e15c8120847f05540b8421995662b1a10ac2031025083e409820103f236ca104c5ed0c490816014824a837b009400881e28373011c03c41b194820b3a0d3c34d0fc9057e265850c8283009c00a8106827b04f407080e311b904f648e80df151104de09e8e8f026e362209ec12b026235d208bc4db186504562e185cd0b963f1a074cc1109be30da063cc3b2186314205fc13b1d4502f655783891c05028605d8400813f2c9c047c59f13ed02260cd84f080eb0ec42c5407183ba0414167406985960b44066804b030a027c268810880cf02cc02680a1206e438a002c3c30946057c337866d0cce193c1d280050111018e0c98186800f0f7483884c707c500060338e27000e38840388d57025a031c05f8075000238ac05e827704e209d40a08e3d1c5238b4718826303720e0c10a80690c7a2c84711400180ce389c0038e21018e00047148b6b047d00060008e2d00ce389c08a80071c4201c46ab812d018e02fc03a81b900d2388c38c802d0066389410c825f01d1000606380bb1c6a019c7138115000e38840388d57025a0a0c0008e3d00c618f413d842280d30bcc6858ced215613240474067817e01d413f82791c5a38a40338e2305e6045c6854067800e388413c8e29018e029c0338e3504e638ac08a80711aae04b4897871920ce00d401986431c5e38940348e6d072a38ea08ac0711aae04540388d57027a38b413a82831c56096c71e414184e238a413b8e3d04e62464713413d83ee001c71080c700e2355c0f781f321723894104820f1c5638ec05d85451c6a38c4376864c800f069c19f80c700e2355c09e8e27000e183c0a0413d80ea02fc08e833f00e206c409e8a05018e069c05d8e35067e11040388d5706fa34441af83631c7a38cc29485311c7635dc170414180ea02fc08e813d140a031c0d380bb1c6a0cfc22080711aae32640038fa90a52389401981411ae6119467f8e308283031c0388d57034e001c29480bb1c6a0cfc22081f70b6206c209ec0c7034e02ec71a833f00e2355c05f8075193218f40a08e27000e183c09e8e3708c2116471881bd06fa07bc5f481f700d104f606380711aae069c0a08e270c7a02ec71a8393027a08fa0a0c63d00e2355c10080c7034e02ec71a833f00e2355c0a08e3708c238c41be813b00d1069e7158637017e01d408e833f00e2069c0d8ce3108c205420d3c1271c5601c46ab81a70c7a40c471281b103de07dc10e8bd100d1069e502833f1c5611040388d5704ee09c471e8be71c5105060a08c38818f031c0d3863683db12ac0b541a780b601d45b480c7034e150434541a78a9a031e0388d571c56031c71d81ed034e389c2a28204834f01c46ab82011c5607b402e807508860a8c7148e2b034e0a1c0f6805d018e38ec03a83a1015e1da429c853f0b1a38f42be876a854738ac0f6805d00ea1fe2148c03507122432143ce2b03da01740638e3b00ea0884713827916d907b60638e3b193207b42ec81fe84370f241ff41ed9c62069c03a8e3503da38cc10d8e2901021fe46588e2700e2355c14386b70c8e0df43da8822843708dc0f68e331c6201c46ab8e3506fa031c71d807504f2389c1108e4f054632c42c687b71c7907b60f68075010632c471382811c7a09e43bf8e2883db01d40418cb11c4e031c71d85d506250746265834e834f14a403a81a703da074471841ed818e086c15081ec834f069c7138529018e38ec03a82910baa38f40e885331c610a460638e3b0436089c03a82911c6201743fc90ea8523031c0f6c1ed1c75087e2ea82ae8437069c7138529018e38ec10d85d51c7a14cc718807503a1086e06385290aee38ea0f5c6810c89074602e80af00460daa0d3c529018e38ec11080751aa1031e063805d00e2355c71883830f09031e3c381d080e3031c2248e27016e38ac0388271231a38a20bec0b91ad1045e72290aa80e301c471581eb1c76)) (q (ReplayFast.packedGroup 6 0x342e142bd801a0af2235c00d08d508560068214836300340d84277801a09da3bcc00d1f051dd600690e48ee300348704761801a45aa3aec00d22511d56006892e8ea3003489f471b801a1c6a3a5c00d14811d260068a988e8f00343fc4745801a280a3a1c00d210111d60068474815f0034057402b801a00aa39ec00d20591ce62ce88648e6f039407088388e6b02b462747338b3a2e5a378c8cb0aad194e1d884bc895308446de44098b3e27b21d2c59f1411063604d8b8b031a0e8425442498a2a23f20ffc1ff0b2e167c50741ffa3322f220bcc09b04d90436086815d973e165c5cc412b9ffa3fc42518f0c821b16642ce8bc880eb32847cd85fb00e9039e264800d02ca3d4c6468101049101d626383b100ea039c25e40c9801a1064329802a815b00340bc40a781da016a02ec44b1695016e0068f3680b30d2c8544057816e01ea00ec00d02022a7a00dc0c9023d00661d28d60801b003400d82d1003a110c24b87490f0d003600e8d2d003a348c00c800d0e92016c02b8497014e14040868ef9100626b43aa4057803a1d2439c805900ae04fa02dc01d015a17c400680190e92016c66c81070906016402b81330e861d54305805d0f1e1d74782847d1d6d016e00e87490036016c02b861104621de2056c01d0e92006c02d80570032003430b8497021a1ed439b8745015a04ac39987dd1af20b146d8412b803a1d2400d86f100ba016c02b822d20260a4c782874b0e6a073479e40ad803a1d24691875109c240843a340a7803a1d2439e401d82ba136400d801d05961dc43f4401da2e61854053801d00320034056857508021d842049099021a0d4c3c288030eea04ac39c40ad8f6e1d8200dc0ad003634b43c7401b83fe02b43de8019001a057426c877b0f223be43cb8771059a04243ce877500361eb409787810e951eb60ff87bd003202b43bd8791001a057426c8ef90f2e1dc416681091a4640da3d0d0c50aed006e3de80ad0ef61e4400686f11df21e5c306801b207631ec0f1479d9a4640dc8a8479782ba017402b849f017a3a843e7479188121e843e087448ef7057426c8791015a017402c87ad0c1a11dc20887af09ba1eea0ffc7850f7a02b43c78d2d0812003400c810d1df2029c3df84010eea200c0958ed0815b01640ff8057027e07fc0568441092e1e440ae87a10f8245da0ffc4410f7a46140568d2319a502b68b881ff0de21ef4056881b06360ad418641ff88821ef43b0875d03fe348c4d641ff9df200343de8019021a348c053875510061f1c3ce81fe8ebb110439ec7610e7a1dec16b875d0f2e3a4a3e1c3771ed51ef63a4815d0f2242643e787bd09be1fcc2ce8cb50f851ef684c874902ba1f3c3e9859d196a1ef240dc2cd22ea132c3c3412d806604b2409c1311d95203609d8d8e8f83016402b813f0f6a10cc09787748f43348c0d791508f031e042ce87c08eeb017402c80570eea36143d08ee69007017402b8d6f1d6a3aac1bb8d748fd31bc405687610fcf419469747dd8416080479247d99b8e1f5e0fc8db08ee3017402c87708f8f003400d81e48f7f45cc3b0903b0f6f42643bc47a18712361a3cecc7f0de11d2624e87488f2f1bc4053805b234e0a842ba849d21a51e4e2ff81388f17131465b47818b2e16643df476f820644e47ac46f18f421bc43b78495093a1e3c8c187908edf1bc43a4c05900ae053a378c7850f421dbc3c0805d0e721d242ba85730b7a1e7437887971a5a16ac3c7848506b61e2c24b900e8de31ce43c280a708021bc476b478b8f0a1e4c02e805900ae007400683530f160d146f881311db91e1e6918019001a26b4084476f8f0202b418587930f0a1854305860d0f2e1574188805d1fb20d6c3c7476b83fa36923b4c13b1e5509262ff841904920be239fca470b422f8a38cc5bd0b0d1c463638be0816302c470987d9200d1bb602a823c8dd3055c0a546d79e9a08046eb46cba11e17cc6a146c98b2a282a363d19d0b1502c63b780b11c0d07ee288856703f51b164a6895c8d7f05dc0ba800086270c4c543834115011ade2c2883c8d6b021400046ab986e1f445fc465da2de03941634309815632f418443498cba1aac1a445c9a00617247de46278c4e2e3a359c311062a3b6220cc419082e00aa1b1cd3706c6390c1e38eee8d5f082c7a446a9994a3e8a0fdc6ef0d761bf4293839d03f614da353cc57184e137c638469d8fd2386a345c24704d50bc60ec82d08183064c17880c0849b1764126468395be2ca41ad8b0e8abf14440e5855e8d0324cc62c467b89ba136c5db46798a3614742e145259ffe3e742be8ff0839314944b181c9039627aa075c0eb030d19d62f785868ce74254183466f8a360ecc2c6466d808e08f2335c13d101a039441f42bd860e0af45c64669832e0c6c89a41918322061a333c187031e13248a041919c8a0642332c02716c1198e1af85568abf157c29346618902101c26d8b448c9f0dac23b46478b2e2c0a2f2c6eb0dd21a9439585e488e741cc89d84728c8b015451945e58bca4522320c3a91bc2241c1f1463d87ea178a31ccb350b222cfa31bc8770b2e21ea31ac8031202069448842c78dae0b1a2e7c8c5166d034e06987b0837f17cc2fc85ff037d05a60b484be81af035c0b745cd880e138422745cb97ba167461445c381de03f401545b988fa2dc21d5c5750755) (q (ReplayFast.packedGroup 6 0x1fb21b4c31b063e320407d80ed16f62e7c37880a505321de41b481e3005216ec2954c839b7a0dc46df46f18b760c7c5cf8c8101da2dec16486f08fdb163c4e946f18556077430590b90fda17d437887628fdb182c1af8c4d0fda1de2632cc6518fa30441b887b299030b34069814a84d70d3c31283d904d52dee5cf8576934308043e1c7c307120df47b347c38f863dca4cbcd611ace0dc46b14995934226544cb425784ae2dea63ed1d71b8108ce0fa823284e332d41384c7585a2011464d47e797c61f9a12ccdcd04b2369a630c1710f9602c23a6cbff18ca0dd463040b18e9a02c2632cdcd1bfa15f46f94c41826231046c24c619bfe38242be8dce98a304bc6c24c4187120ddc7734c3b85c61a6c3218f48987304bc6ac4c3780a601541684c318f4630c41c483951cfd30c6744838f1cf530be221814905a11f9e08c831f044e1f9a613c0351cad305e6ac912f1ab5304670a8e0b0afa374a605cc0b072a0e0c7414c0b97f20df47444bff9c1a375c2be8e1e973f2e7c52247658eda1d925fcd015200215f47d0470f8e1e1af41b886c097d71c4c86d810505a12ec62198b5186962ec202dcb5100b52eee88081b905a114667d481ef0596354c1684117997a0ad484a85191775031e08b80c697d30fa41f68af08a3317f428b851897cf3e8c18f4bd78c0e144a5bdcb7b17ad2f8e18f849d0886055c5404bdd87a618925edc0dd21292f56050831e97a3137c4a040c7983e319427080c6822f430c08b80c69783155c8da8fa91a81274e2c889d2976b0b2c166805120a92ea65da8ba917aa336c5e04bcb883a29125e4cc61185e302c66d8c74978b42641f68597107a2ffc6128cb519c2310436784db19212efe1fd836d07960cea120c0530482009c0844bbb885618025d3cba705a11d663ac8bd497730c7c18d892f06192ede10486148d0f0fd434343f7813a0fdc28647d18b3e27c20c6d08d0fa203740c64bb3957a00f413749eb93d60f720d8c1d703612ec65a882cc93a327442cb89dc945f1d2c1654a07851228ba145c28b140d23561f38a8491072144335c59d108d04f6335813d11051e0614b88628e6f1cdc3c088d49673164459c486384d209bc4199188900f201c618886317010cce0b88333086d2d462ff8b50814f0ad405344e589861392073cd3901cd173630385cc92530fd482946af80661aba2bfc4c70afd0bbe17781be8a9f10342a74465898e11920e0c3bf038118e631c85970b1e2cca403c905100e06944944baf83422b2a5d5c103059a17e40ad4ba780a6326a5d2d17f22ca0482133d1610526099a331c5f10cc52e7e8b3916103b20a4c0df82689733165c59b4093812646da1a1c34506862baa5c7cffd20220ddc70d4b6b9fb237bc1bb8fd08c1f183c2fe8b6b0e952e2e0ec82f122ce0adc0bc8c9b0132456a0bcc25302f1099e0ec82692086459c0ec822d075206fc1334b718bfa17cc5b7c5bb0aad25364a690a692bb0d1457545198a3225725b6c1610a0d2dae1b3855696d310041ee4b6781fe44e48b14b51856e10fc0d3874a95cb1d2c5724b4f881a016a5a5c3e51a51063619e818c95cb1d54012805a955f066c186493392662a7e1328cea953345e418d4a93835e20f2053c0a721292a0618d8a7ba0d2065c0a74a7783b6343a525d07b1249291e2d38c6a91fb28dc340416782ce23f2416c167097d200e15a8803212914f64168b3c82f705ec74840e981d2137429e4a41854228ce11a8e5104650446060819302220b32516ca1103b607545074a298cd20c6c0cd847694230b2c16881010e9511be0cd819708dd283e3a5801d0599282e6a7884693fb282c4fc859113f9282e2ca859f1665111615a90651416111483c4a0b856a419483b82f494130b2c16689e3837a278a3bdc2b70ef5280e1818c1293d7005404e499f804e1d523a6d1df0e9a37c41c38e00933b02d47644993988a136c61449638e96257621f82cc92ab17e44d6494d98fe0c1a3a4c3030e9124fe885810892670134028818e925f02a41554913902a0d8c4c944e589ca142244dce8b1c2e3bd48c08f14901320240cf81a31135244626d8c5e8a3f147c8854085900e21dc042883091531644454490d8b7e420a480c59f0b22292a47ec00d0981237e01488dd802a078a340c681186912660a6814f008a40fa0afc49902bd231620584c502d2032c25f48bf815213c2411c83f0055170e65c8724887f0414411434d89a20d3421c84370696170a1a6c4d1081a1cf42e1834d087d22c641f835119a11e76134879d04d5025600880950ccd218628185da907f46b421c416f819605ba41cc1130bd1208e079802a9037166c52142c7880603941638420900711d416547f988261dd23f9c0cb02111fa62cf8a108fa7187c81047cf95ca1f1e2c88ae08cdb31fc07b82d118f619b40a847c18b3a2b5a3dfc4fb09ba13845d847bd813613540c547bb899a465a3dbc61d20651ed62cb8ae088d734842358cd8831b13540c647af958244c457447ad88620b323cec04d03c91d7e14f80ae878326742cb899e86c70d8c098801980321d7c1e083c71ac91e5e16b8a5a8f23296c16a88448f1f01bc1a84787832e11da117c231192608ba331c5fb0bfe198a3c2c19303111e0639b908a8ef70cfc167441995c2165c573400d801a106233cc00d0cf113b600684ec8b87) (ReplayFast.packedGroup 6 0x6ac33b90f92336019401a8e5c84f73db41c48f8484b3080413c82db0d36190c3d18e6b071239ba01dc6990cee06aa019c127000e0c3c15f8be30ade09ec165906505a2110c2ff85f90be60ae415b8d3101ba03ec23c831b028a39340158c7b063e0bec17780c1054a17542ec809d06da00cc5d4830f00760cf41a7857f04b22c1c21386cd0db212b40fc820104f2368a256c9bb1392275c4e1840309b6428212cc30f12f21d4c10589d2807709c4583867b132e00ec3eb834503f209644a9403386da1f1c2c8803284f709ec18f43039dfe3bf41bb8d9284f7001c14d81bd0dd2001c14d8be304f615bc06e805103c609ac014817106060a6c02881e3005200840de85d9017a18443818b610c4a13b4256905a8e070a6c87183dd17c1171e2e38dc306f236fa2e3c38107263dca13dc00704f631ec2e346c98d9207f41008dde8d9337141088f548d3f37147ba837d1f0909ee18f864504f606f4374469d84f20a0413f8f9884f7001c2b78645217201440a281e304d63e5418f80290baa1764871830f02e20afc13d83b70cd2164436446698d3a1644334469d826200bc01a8bc28cd30064579464598f6001a295c36d0675001e00386450cd214ac30a85f309561c4c16546698c8a001c295822918e919161b480068a57001c3348d1d000d0cbe097880c84e31f0c64140079796001c11cd0510c35001e11c82cb0be618542bb8239000e0b4464d8015059617cc1384239800e08e4197835f8c2a17cc504432f800e08e43088a090aee0adc0f1801504e317f42fc85ff0b76281211cc23914fa0774003849f04e2185484385ed0be60824166834f0212009c630427183ba18442bb90b9063609c41a98645065e2dba138c00703ba09c415a90950212032c5f343299146167443c4271800e08e42bb90b903ba2e9418f90e304e23b3c42a4271800e04445d28239093e042401380cf061a16ec0cd852b01b217d481987cb10aa0d8c57b4007800e0b4406e823904e21274181c31b05f62ea2138c31b05f608e424e80dd08f22f242cb8bc518a909ae86b8352800f08e453e8007186e0d4c194834f04d608e424e8615196a42e488485ed0be6189416683d301ba051418d82fb1792165c4e88c250ad230c434e426b800e30dc11c8577069e0d4c014802703c60c0c65a82710bf20b2412986e904d509c61a9832b093a182c643869f22121c0c3ed8722800f0d7c11c849d0c2a17cc16680dd06360c7c17d90e304e22ea4058800710790d7e522857706be0c0e30581dd0c42425465e82b501da0c6c40187790c020c7c181841711e63e8a1afd0b9093a0d7c30f862306362d6460590e30ec62f061f187a886bf15dc85c81dd17820d7c63e831e9933128c3ed4c7d859a0ae4374c31b0f621ba21afc2c906bd2f063058bc1059a17f45b74bc181da0c6c18f830d0b762f040558778987740cc1a74c27804e00540844c1199360b42605c11906192c8616d82790d2a35fc5908d948ea71d4c6d04bff84f20a046ec4bf98a16130c89b45c794f6171c18b4bc39cd639e42be8e80973f0ddc5fc492b8f620c6a334c2d1008a150e49583bc86bf150c1af45c7829e19a48344239973e19f411c85c7063e186c30a85ed0be60b2c85b82cd00a2042406587cb210e16dc7d186150be60b2c6849087059a0144084802702e242dc38e867d06360c3410484e506a60ed4058896913b3309c61d45c7861e2e7c33e82390c2a17cc16582cd00a20374843871d0b6e049c5f1831b063e0bec87182711786302c6178b7f10320fbc61d8bff18220dec70485c713b130ee5ff820318f930be1b680b0981716dc12b89951c3e080c6e54bc385f6014406e85b7057e2f0c6179077181530c610b82011ef20df47c44c2f857e097c605cc2f16fe0d4c1958c0b184e00bc61d4c2f8162232c6138c311a3e0b8a613c21704021b5c7c8857d1f012f0e2db8257132a085c1008f9084e30fec08c830d04e23e8a33ecbbb06d334746174239973e0da42bb41d38422082c1008f18835b082c1008e531e423c6c77d8177168d00ce019803b065631f411c81ad03f20b8c34b86950cfa437c0e98039182d08e66d58db50afa368a01dc997190600ec3eb81ad03f208e40e947d79b5236b41b88da6806719ec19587d7187600bc0198e5504f2394a33dc9a1187600bc0198c2686d30da433d85bb1785320e6418dc2826326841438131187532464d08c8d827630ea5e1c2d11936005416585fd0be617e42ff8b9f140b35cc295467b8b7619ea3a9cd931b6e1d4c6af47bf8f7e274c10082e318761a540178a051c7e39648748e5a93a73c741be8f208cf70da41658b9f06360bbc5f1867a8faf082c1008f291e2e15f478f47bf8066082c61d467b859617cc2fe85ff0bf246d44658d730182419455784c10fad13ee3df84fb0cf62f0a3ebc58f018e274c3ee87d718f90da61b4831e98cb0b345bdc5f90c4904c60988d848de31d8c3124369973e2dec1b485bb0de123762c888768de30c6c85c88dd0de2319416680d31d9e163c4394c6583ba182c30b849f0212009c29585f5206620f246eca090bfa0adc46e852a8de3182c30b849f0de20b342fc80d320663b3c2c7887b0fdb167445246f184be077430590b90212009c1a986f1119614e43b1910a8de3182c30b849f189a17d431287cb2066130c1dd8c651342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143658ba509d63b3c54a80070062077c10089790b2220720efc3dd003236746bc8175100900c60bd8dc71ede2d1c73340079f0e3afc70880311de10016003861d000a077c16582d10be617f40228369127d077e68e80048183020c1d78ae4811b0d4c19580270a36162c12581092129001618f80050182001c1508293011a1dec16590650bfa092c8098718839f04642a387710cb10236002901303b6030411386150be60b34084802702e2001c85b87b7069e0a4c150808d05b906a613e8dbf0a5a372a046c005044e0304003861d011904c65d08b9509c22e4a060c005026241944a6800502620b2c15b8d3302623334098844302620b440a2800504420a4c53b829f013a419416582b70496478c3a585fd024e07dc00382bf0fce404c5f1831b01820db42de80dd061e39842c6866f069e0e840ef82710cf62c82098c00503aa04c41508575039d04c600281d5026206a40e7d013046506a600281d903fe001c5f1800514ee04c48f18ae502ba18542f79013185e206422c415d87f6151c7304131a18a001206cc0d909f6226a06cc69f01b204c41398dde82630df4088c2731f7903661398fbe80bb01746e1838d1ed501761c983851b7900160028bbb06d20012005cf751eda0dc47c24005863e001414d805d00160d7a046d0b700eb1f2c30d405d801601d43bd8005000e31ec18f82cb20ca1754125805c80eb002c002800718f60c7c2ea89e3212a0b34684805d8bfa161a005c00b199a001418d82fb063e0a940058cd5059203b407d80dd000e32cc0208be30c2a42e449585ef1a7a02342eb80750e9234242c588190162265402e8302818b386c1008f8c811b176c16d85848017001c005800480670ecc26b400b80160b2c83285fd056e0c7c63d85d50496161a005c31f095a31ec2ea805101da3e5411a4005801633340038005174e15dc1688c9b009600b400a8443093e1edc16585fd0bfe18445d290650ef6187418782bf06360c7c0f78a050a7e093418684e5076a00cc01c836302b900e6437859710e500ce13881310fae00640fc896a800b002c16585f30c2a15dc00582cb0be618542fe8007000a232c29f8584800b14a400582d108860c6c18f82cb056e07bc832811105f605145f185f30c2a03ec06e82b90bfa17fc09380070c3a155c1268089061a2ee40558255196600ac19080330b1613042b684d7077e00e44ca84fb0fba001201cc2cb056e0b440f78145024e0c3c15f8038811707ac0e740398f7e001417186970d2a192c86f8c17011600e404681771b21001600287d8815b07e46e34005815a07e46d58d7b1b2235740028dac815b36846af8d930352370a019c77f075e4752005c00b000e00cc15a909500a2042406591bb05f101d61e5836c800b03140bb8004801700cc65e8007212a014407680ad0016421c8e98718801700cc15a80070c3a15e418782bf0aee14a428a860b212a474c30080dd00a2442c1518c1314060be48ca84b3127e05ac17d90b900ea049c5f1800b094212dc20b80a307f6418406c8995064a00645c88b931742336c5cb432584020c947b786511eed0c961b286511ee60c947b843659ece3b341b28f6881b3036400c84750a4b37e43f18e0488eb11d428cc95d15e511d66c28df106ca37ca06cc25904e100ce01980d885bb02c40ff42358b0e162404180ac81b3001c30a90870bde0c7c68487188077162c1d7874a806741440198ba5000e127c5dc84f50c22187418782bf03ba15dc28a893f1d9e00ec16e4033863e414468480070c3a18442568577059214543008bb90017145464a8475066e162a003c00718fe002c5dd800b00661dec00380d9054208d42b8911c81b300cc06c8ccc89db3fec7f983951bed0ca66d78f4106fa3cea13dc05306a5036632280330016001c18782bf174a0c7c165906505a22e9c2ea85d921a214642fc8c9b0c4a0054016804b0886127c2b7836d099a130c1dd80d9006a0d8c56b40d984e232445ff40338016001c0198c7f037100d639c886e806700cc16685f30c2a00cc1668007212a0c6c060831f21c6002c5d28ecf18f6176413d8035155e142a01ac2cd0bf20c7c312903309ea17642ea85ff06360bbc63f90b91d9e31ec18782bf09fe15bc1b6823d0dda0ca400a88dd01b2006433480350402205213dc49f08ae1f2440585950ff900ce0038c7f00160b2463d8a088017001c13d8033199a001c0198cd518fe002a256cc8106350f4e1fa87cb0c3e1ea43b1400b97c6002a1e5c8cb20c2152c3b181548017001c18d82fb063e0a9463d907701ba00cc30a90870bda2304005899517520f2c8ae405d842e080c6df8d7d1b8601746e34303860608047c48f791f1a3b54225864c879718942eb89d905b70f2c1fe400b800e0c7c152831b0016064c16d43039b9209e46eb42db80fe02ba13ec52f0f29002e003831f0066421c46086150bda438c18d8c7b20ee0b24028812720f23df41b6800b04d602c2005c31b0b7e2abc18782bf0c4a450c26383cb07a609f416d874d001625e418185670ac6319a181cb8f1932367a16dc20112f20b6c29283830f650b6e1c78b9e84fb0c0c13e874d1b8e32646e0427d84fa0b8c34d86430f4639a41c18e5e84fb085c36b827d1f2100ce003803304f73474168804518fe150a019c0070aea00ca0d5c27b1b8901961e9834e806b) (ReplayFast.packedGroup 6 0x774055874a805b0f440de841b0043001466284610c1a18544e0909905a2326c00a836b2026151418f8005213241944e082d11936003c5dc8761009600b45d3830f057e0c6c0c9802107820fec0d683f715ce09f456b402187f6008413383f7006230e479583c70a3100861fd8287004232346fa41bd87a20edc21481bd063d10ae2cb8974837b00144e0909908560ad484a80510212032c35481bc885742e4002860d0c2a27046629099177207742bb862509ae1044215847709d234ba215c41101a226bc22e8bb509821d2c1d98b7088530edc20dc0050c1a431430a43b7800a183430a83d1076e15dc16585fd213227043bd8aa7063e0b444e090991936012c00782cb0bfe41943068bb90b761d8465984d704da13a43bf841a876f270484c82d11936005400782cb0bfa17fc3bd9065202634cc14f82930496183484c80af0e320edc31284d709d2106e23b80d109810f4e1e9847687ef36b40fc8dc287a7051423643d1800a183481d90891382426418f829b1412478c2ff82b90356005446f8f0083570a6c3a1836b1451017602e81aa879b167457d43cb8c3a187c83886230bda17dc28083cd08ee03440c543979a7e0bdc0c08cb2872333d40c3438b8a72117a02ac05504d50d7e2518e0c86330d7c18c839707160e446fa437f93361db41bf8764800f0f2c003837707123f4a1e5cfcb1bca0df47e443b58c3a14541d3c7670ff200aa1b2cdd108b10d7e18c835f071a0e14709435f9bf60e4c7fb40db8c3a4772010c02107ce0fb44d4402193960fa44d24005800a008468e82d0800b008400280f702024404059c4ab21b50086002802106be0d9406d83a7093e0da418f83b504ca02cc1558227078b18542f689ac876b00141b284d5078a0c6a1d3cd1517621dba1b2c00506ca0e9c18f84cf05a224cc32a43a7800a04041b2831b063e133c1b48a9f07890da64aa82ca86cb001406d835f1756127a1afc61b0886008482787a0864b34540818b5086470d1483e431989da0c641c383891c310c66707838f203900860108005186e422418c834f06a60c7c81b8029065607d43b143198632040c632431989a613541a7402186320084659800501b642243b7849f18fe0c7c18d81f307a645a428443198042001406d876f08d6115c38f86248043001406d84d3099e127c01040db81ee12b2010c61b234e077c22180050cda133c26a84c909a6188c078810106360c7c63d82a50bb2237c0f1841b0042418c06d84eb017a13ec01a8b5b017d09262da824885b721cc43283eb10d9001e6f383711bd1001600286cb000e2fac2558bba846704bc77b4117986e020c1958962800f001c08b404f89d600c454a901a806300c444e83e910e9001e003861d000a013c11982d0809f43140278007000a0b4430e82339a6a110a027c007000a32cc0278435085e077e87e82cc809f00140038cb3009e035e30a80d70c35013e00286cb000e18740278cd305b63c1c8448ba518f6237c0b881df0c2e02f482e84fb017e21120efcf070c3a06bc6598611085210c484a82cd0bfa0ed4363404f809e045e00380050c3a18540ef861a809f001c30e8005022e15dc027904e822f08cc0028007022e15da181c87310ca21b44348bd310d5045e30e860b209e045c5dc4233800a1b2c5d280070c3a0c3c0eb81dd19a615dc8dc86250a2a3254305904f022e3c1c85c842912c610c48e8853f067624b418f90e307f60afc1198ae71d9e166431b427d87d62b7a119c4eb04b2149454a80c717d204da0f5c4311965001e00281eb0996001c5bd82ca800f07ac002827d000e429c150835e800f001c13e800503d60c0c1198055099643641fb8322860709f40f58007000a0c0c192831906bf18b4669432591be24a41928f0707750c9685c876319a50c8e7838686864316444374303a1c60c7a0f5c1eb059617e400281af000e2f82177c2cb05a217e469a42e385c631420d6c20b0402204c0d642e3825e1dcc6c342dd89d602f427d902305023e2a0f5c27d211207ac11ec575148107ae13e90890b82001c00286cb03d6186c30b85ed0be62e9438e88df035e0b340b8810506a2028c7ca8c2120ba0eec16d80bd09f60b8c48941eb800a08f40f541a9865e04ec0d44251973a0d8c438423d84fa422400388df02e209f400382db000a08cc30883d105ba13ac27d8723047a237c39181af077642242e081e3020a013438e909504a225a4171c0190baa0c7a00cc2e31b8e00647028e1d0a662e6a171c2011eee3dbc7c38f7f1f1e3d2c19183a685bb08cc308870f05ba08f60099063085608f216ec23321121b2c18782bf03c604140268ba50e3a4254138825104b20c7c2ea8bfe84b309c4620825885b7176418f427d800e2912119c055086608f2003c005000e08ca133c0610359095e4d087d684670b2c15b906522b608cc13482ef062d08ce16585f90d960a640348624800f31ec00380050d96099c2bb82330c35093612b8758846700140f5c70b0c2a077e31280d78be61eb2003c005000e035c0ee81d70106258c195873d092e334206bc007000a075c0ee808312c60cac18f829b21c60a6406b8f070f51035e26890b080630f9c1f6887a800f0c7c002860b0c2e001c219842f18c9001e871800505360a6436582670c16185c24b84011e0e075c0f787630c4a045c21882cd01ae)) (q (ReplayFast.packedGroup 6 0x15742e740c9860e001c0348788809f0af41b5846e803b187400e86250aea035a00ec0cd03aa076c4b1851b004e1cf430e800505c6007415a8601009e026405488bf02d61314064404f804e1cf402784c5076620b427880c8822f4564421404f804e0484275816b02320c8419f860b152a07d42de836d146639843088845009e00c42e382731f8100760ea80050592096404c83a9045202e4809851b049608dc2758307004e04842de836d03c60e8408b861b08f200743c48a95060600c47ee401d89d60c1c0d2801d0f5e13ec56b8fdd1cea0f1c7e7401d803a15844048ace84b3096417442c9804e13141d9816884b3009c090851b0c3a0b2412c860104d60cfe30584eb017e04fc0d58611065d0c9609f878904910b8e06681d503b60b8a190c0a9055905ae0b58b8c861b03445a682f685c7258c17182e98a9e06da171c9630a361cf430e82c92069033616585f320760332117cdeb06ee3f52066c22f174e0b4464d8045000a419418380cd22fe127c22b813f0f123f34403824908ca0fec1a182db1fb509262758a951fc1033611782d119360114002906505960adc2fe85f30bfe033412480a90496047417184ef0b0e11dc2de8cfb0ae608c2171c465036d09261568d32845f0b2c1689065056e10fc12c81050bfa17cc2ff861d05c61b1c1d79073049207d42ba822e85c70b2c1689065056e0414125803b036d069656981a5165909ae00c882684b30ecc462403b8bfa00ea094c57f098e04a40154251985244ac62241ab8356031a11bc3af0b15078e28d858c839f169452341b7836e166c2cc8597142906de39f859d0b3e286a0d5c1ab035a156c51b8992835b03a462584db185906ae0c0855b0d0106060748c5e82031c6452240b39c920cea00cc59b0b3e2292002c0190009026638990db00cf011416840198bf2006468e82ca800b0064002867d0032019c68e90bc80cf478c516801501660062010cfc303fa3e22002c0191a3a001200ec01d006204bc77183711dd500767798e89025e282a002c019000a0b4416580450be617f484c89c1127d00660108005003211ac18f831b092600742fc90cb0596139c7d48d4b07961d8a00ec021135a00660028021003217e43ad82cb1a4a00748b380672172026463d8576813317d41b38ca31835007600c85f9059634942f685f7003a40ec46f9089207600140d5831e803b001400c85f90eb60b2c310831f044e2ee200cc01918f6478c010800500321d6c033801d004e005420985770eea0d9c15a860d063e0c6c69782990e8a1e1a033ca1103ae0774507401d804228b40ec8293005234ca00cc31f000a1d6c04c91e3039e0a8446f802103c60b3400e81b7035a04041358f9519ae00142e08fa9061e17642ea831b206e18942c38067169a13240c083bb1efa066c11b825112263314844845f0e5e0ba4190801906c613745ca4237998a0afc22f827104b22ffa0f1c0050eb6073c01082b50bfe17cc8ce85fd0baa40dc2c38be0839f02640d68021000a073c66b82cd020208dc0f1826b014206dc662846308be0b8c0ff42e98e662ef2171c06904fb215c133c59710a108de00282270eb5073e04c82b9056a0b240e782b703c6013401086670635073e2f99116835b008426981030ede30dc1928a9f031d02668f18021000a41941658a110bfe17cc2fe8099035a0cc481b8710835b0a840d64099a0ca2ee401082cb23c6419450882b7049617f48098099066216f42c68a448133008416585f3000a42f483282d10bfe0c6c5a68477033634ba010c0051a5a0082034cc4105c500b6311861f0c3a002489e8bc08043001484c80210bf20b341658051000a0c7c7d48763138219940844021804200b463d80050c1a40ec4e09099013201a418f80050c1a18544e09099207628242ff908923c632d415285d9035a06ac83889ea8133001430689c1213240ec50482b50bfa17fc84491e30d8e331c0d6831e805b008465a802c80d330dc1358ba6805b00144e0802d0c1a185484c80210aee01a404c8c37174e07540468a4480d318940ec8b77012601a204cc0050c1a18540168577004200143068615013243148324099800a2f548f1860d0c2a270484c831f06360a7c11385bd061a2d6c16882cb0ef632b40cd85ff0bfa092c1ee8cf908ed00b6002860d13824264010827d196a026416682cb05460cfc0ee81bd074e099c28b90cf005a0c7a04cc021000a09f465a860d2026331423c89c1213217fc15885fd056a0adc6b9835303ba30dc04c82d122b609b413780dd046e0a640e783dd074224b4626846108b60c6c17d83b705d22d7447f81a110bd0ba61e0841b05d2225c0d0892685d3423436690f505d1106e44281a1123d0ede1db8ab70836245c42e81a111f5106e42d81a111f10ede1e083b70836245c48781a110d5106e49183d087ef22542cb889087a32c8c2cb8b1c876f0edc26e80bf238222021e0cb0115be0ba435186d1084e42341a28c34876f2fcc2cb8bf48717165c5934353800a426430690130bfe35cc2fe827d138224fc1c5802306a606f21c5c74b0c1e16ec1689013075e1a2418f427da026270484c8a09056a2ee2133cc95076906f603e8083014a2da20d6c29b14521d0a016d0e301420f72010c3d1000a183430a81bd004200b42bb8005198a183430a838b06ce0ad418d8bb9061a) (ReplayFast.packedGroup 6 0x2141588479020217f42ff830706da05741ec817e82bb2efc00341318236005c53b803300d20bc48b382b703b202cc03f816f000a0c1c2b98bc7037e05240a2910904d209b4118819d0a9904a66f78fdf06fa3f6208dc01714ee00cc03487f115ca459c2f9903b1cc2041680985bc8203173c06b87af0a7a14442cb80c716aa30545a24069802e00cc0ec91670be640ec0598069107902ce24e844280d3005c53b803303b201a417891670bfe17cc2fe90490fe22b94059883320760014183834f07f6027408086190b7a16141d98331020a18fc084c22b04dd04161168295017a1d1c08284eb09f63f8c1408f62820b046c2394101a2ce17f42fc85ff092a1894079c4d7076614aa059c573178e2f640a4834f046202cc46589190b09036e18a8fb680d347541344033802e00cc03480d9893a469a034c017006606dc5228b6714ee0304693806915ca075428d8bf081af2c2c56282ff156100ce01989fc810b13ec1268fe280db145c838855080b707d4118403380b6005c019806903aa076c03680c1207617bc5f840698c3a0b4416580fb0bfe17cc2fe80688067005c019808503aa076c3aa8d3d011b40ec0db403380b600ca042c2d1059603b407d85fd056e476401540338a3600a45f88033196501fe094857f003e1d52036c61d03b607540608bf10bfa17bc28d82cd054606f43aa406981821b1a02dc6cb002d00ee2cf88c68073165c455401d846606ac0978ef4802f007400b8099075202dc03680b9007600e460881d90452178c02d84e3069d016e82981b68077005c04c806d007230440ec8017013202a4002806d007200ec6088229017202dc00e8d07202618542f7810101b6178201dc2b5212a1fcc5c64039802e026405c80050752007487f802d19a5005e00e8005002e0ad4832909503b600e48d38a530212032c5c680a92296339201cc01d202634b400b82b5212a0c3483281db22ce188400284970212309c13d80cb02e241e45c682f9229632b401d8575206632cc43084c30a06160401c80b110521684432403b802e0ad4002909520ca076c00e84970212032c5c69167195a452c17c9079202634b4613817104f60c3431083211466184488585830f961f4c829827d007302fc1b18069026100d615a9167036d005e00e8005060e00d4007801f015600e400b81090996125c69684f30a0d00d601a803b03b2110a01dc035003a469c30b85ed010900d602d803505e2076464d8015174e459c2fc808d000a0074696901322fe05c401d807e819318dc051c5990fd9027603e85ce806b007401a82cd0be640ec2fc8085a06606da01ac05b048200748098035099a32cc04285751219021600e8035099a32cc5224035803a404c696917f000a016c18381b7207615d42f982cb03b6417c084802702e202143d781a50069021618380d701922dac0d2850319660274450808511160d6c738409d8aba22a203fc30703d501f62ce859715f1016e00e807d00b61e4c166405b80fa00742658005060e03cc082807f086e016c1a8832b0012189203fc5ff169d016e1a5805a80fb125c00e403b8f96032200ec005003a029465e8309013200e400b89af015613bc39d81a5017e1e0c3d387a50f5500e64d7807d00fe3b3c3c48d130e61007601c81d90076459c15a80cf011a00745c5883c807700e48b385f30c2e00e4178843116f6459a01cc01d0072469c5224039807200740278a448073007401c8005088900e601d91a7003a0bbc0ea81db12c600e42a78be080730bbc0ea81db12c6009c01d801d000a10cc21880d916c6028c04e8cad02520fe408e83db007241c406440d98862001406c8bcd0c4a0c1c1ea84710aa605dc3ef40d9886210cc00e80d881af1e2406b832e81b30f8c5f0403b803a291201cc3070f5e0694422401d800a00748b381d905e217fc2f985fd05720ad4067808d0076326c5d38015009609b4137829501b2057409f8039027e1e2418385f30bfe2f1c1b591050192115c124846507f505768bf8b5308990366002830701b20574809840103c607ae3d781a50071078e1ee8cc70191057624f83fb03c6032422d815d0ae6090c172415d87f6078c0648231123205720f1c3fb060e1ebc0d2886510ce0b6c43783471f9505761fd830702ba1e240188fcb1fbe0e3c6f4415d860e02fc197815d034b04ec0978d8282bb173c2b283e102760c443138dfc81b3127c00284611692046406c8307000e1e243ef8311175d036601c863503422b7a046c1d90f0215c48b6403b803a459c15a85ff056e0bc40828963059207642f980cf000a0c1c15c85fd0076023409084eb027e2f1c3c488630492057427b884e819f02641d480cd816e09ba046c44d06620d9c22c403b803a07ac178401d803a08dc01d404f893e183481d403b819a076c12c803b059a007408480cf0196461c0138bb503aa023400281f7034a2f1c0f18b8d05ee07d4054914b02320c84656804f0e260dac22b813f01b1078e5e381db0212033c0138005060e0dac0ff845703c62f3419241ff8c1a11320d2c109019e032c8c38027093e18341da81a506d611dc82390450e2603240ff403b856a1d2c102803a84b300740db82378aea42da0f1c45703b607540468005060e078c3d78edb025e00e20f1cbc703aa02f41148619049616f433a41a5971a452c32740d78a7a))) (q (q (ReplayFast.packedGroup 6 0x74c3b58da0840f081c0fc820b1b71090e0a08520848316741a28a7e846f0d14116423587da06aa119c5c30b6108be3668721044908b6243860506b6137c8d5415382a6131c32942258622447a10ec6d30daa1bbc29382c10bd508661f3907c840b126c5e3417582ea44b20ffc591104107b64b0859b128507ae2fc903681eb0b14213409781ea025a0f1c02916f9076e2cb8b4283b3168c32c41d5848e311c679871a83871644535410780a22d5c08341b1857606c20dfc59d14cd06f615982c6836314740e141ad800e2eea02cc40d00b106ae30384b4835316745424167856625920aec16702b900ee4d1803b1055067689b8fa4830316842cc8a5482ff0a4c5ac4179806a1ebc1ad853c82d716742cf89ee82cf16742cf894682bb253c2d089a682ab24044e74135868246aa098c9df120e0f7208dc51523a100ae0d8802a822f013454f410d8b32165c5b94105800e07c438e91b282072c0c080c597161103a603e8b350b322bca046c08d01d103e62cf8a2280d3181c3028c22801b003401540019c963a54000403180620b6a006c00d00d103a662b859b1475039e2cb80d18b3e27fa067cb2f0e0a2b2a061c4c919e903060688b8d032e0bda05fd14b03da2e32053c2f50f720c2a04ec49b234d026609a813b1ad902362cf8597147d021609a812f1d190076042801d045d02167e48de507023f32041ca3920d1020624b8cc319a100ce0908132803b0e341b98de6802f0c547d84007800e007400b808d2065005e0038017099e32cc01981d917c100ce00b8369000d007600e803322ce2912019c00712aa005a00ec0070a92005a003c017000e188465e82b520ae419484a8a2d22ce335c0ea80dd1a7e0c3428d8081013a00742c283a1066235543e68603006607d40418575234e0e5c2ee85db08f20bec11283e5010a2a5404c8f5f111a22143718896813321fc252888e810b06a408080be80670cc46a2401d802e001c65e8a2d056a459c69f808119ae425482b80330106021404c809d09d63984186888308ae007204ec1650992105c1d984be81332f1c042c083000e005c15a8cd720ae127a041c007056a188400b8cbd145a459c69f851b010900ce0038017056a459c69f8cbd145a0204730851b212a335c83281db03aa415c3108005044e08a410e8033069e0fec042849f08ae020c1b6808901ce0b72042c4132069020e186813f022d020600b8007197a28b415a91671a7e146c83281db03aa335c82b8621010616f4019cbc7074e127a003c017000e28b4040800f003e00cc55a823509aa030c041883c800f005c04280068107469c81d8083009d001e00b8033000e39840148a4503b205e2041c5f319ad001e00b8033000e020c193883c800f20f4019851b0b0a0fec0038017065602640db81d92326033a04cc0b10219001e1958007013208a4221409987f602f4086400787f60cac00b876f07660cdc0028027060e184404c809d000e043204cc017045242f404c849f01524114548406d8ae62f3a019c0170066020c0368a2d014e404c2df40a78102325c723836a80db005c019808300520cd403680a72076182c2df40a79c8e2fc40ec91930f0101b6019801700da0cd4041901308b1020e0418331145901b680985b680670014183806d0012005c81b803280db00cc00b806d012740dc046c5ed207501b600b8083145a0ebc1d685b70ae6182c0364033802e00cc042d1a7207617cc66b82cd0206013a019c033002e021453b8cd70bfe17f407c834f06761d74040858b0b75021600b8085011a0d3c0818cd4811b1dbc85b40858066005c2b985b7036e459c0ec808516ca0d3a042c5ff0bfa0cec8ec8a2c806700cc00b919319ae17cc046403584322c62019c131002e020c516832b0ede013c0824017806632f400b80a7006a458400280e9000a005c0199161006a32f40538085056a18840aa854b0126469c2de4093856a18840aa833508be1114730854b06d9021601a8085099a35340194085812600d40198cbd002e029c8b08005010a046c06084451cc204c68d38bc70b79046e01382b502d6131c20b84f1097103a67308444818300cc84a8017029211e40428093006a037483281c5197a029c014909122c20ad453b80052296059c2228e610a36168c06085f10c060cec19e860b0c2207d422c8a330bae03a2080c1ad030103a608084270da61b34377872101d2046c0ae81310fd22b82098c1311d3505768928ae8823728c42cf825081d318a427d88fd01d215742888526820304045d68c0917de2ff46018bf706b6157426d901082031f8431487250e561b3c37b8101023604c41d28ae082630e547698e04823740147c384fd0a621aaa080d12515b103060198cbd002e029c8b0803501260ad484a8cad0c420cb406083dc81e730342cd8a24818340ec08c4085806632f400b8a77014e00143068084812700d4019801722c229dc00280c10889021665e9095005209dc15a862107a6452c5c681ed0c4900d600b808501b200d2042c033197a005c053909122c2001401a903b0be217bc306860b069e11140798cb280ff2bac2ce8b0280d30ecc19d4035806a00ce01981d9088600cc8b385f32076046c09885b7002e29dc03487f115ca0bc415b81d9016601fc0b7904901260ac42fc8005060e11e424a8149028a44240ce86250202) (ReplayFast.packedGroup 6 0xf0a051c85100ea211442c84b1109600ec42784df0c2a182c429855d05c501d685b803b833e2edc01d819f0846028c5db886510ee0d3c2cb807510f502c62cb888a81470b7c1df819f08460d3c05180750b3a21ba03acccb0c2a182c1b680750bc602c414b805680eb18542f680748147067c05142df833e16842ce8830833f332c0cf41ff854218f20cfc19f078a108c8438005021607fc47188f111d2239c469835b01c60db475d855d11dd07fe0cf82df18fe07fc8e7432f8b2e2c420ffc19f210e0b7c63f81ff06032cec105c597166107fe0cf9087000a0f14211810b03fe037c30d86150c060b7c63f847906b60db475d85611612100c10587f685bf108c0cf800501be421c0ff83c502161854301861b08f20b7c5348a6112ae158c1ad836d1d750b7e16b896f12ee25b416f8d3a85cf251416b89e081bf038406f8a5e83ff0f14002810b08320d743cb8c7b12d227b41508a410c7a0ea435a8ad6833f0f1430d84230c2a182c23c85f10c060b9c0038301033e018416c8ac7158a238456a8acf03fe34ec1ad86d30d9a1aec37e86d9073a144c8bd85cd06822b4426c8ac919422b0a0cfc8af033e259a180c36112d10b9e173879115810b9e17382d5033e234a173ca59158e2b14567902b05bf100c1ad820b8d9a1b64097845283ff259c2b18ace831b298453784e114c5032e1d480ca825304a41978fd3070637a20b7d0892076469c2ba8a410be2013c86d870d034d05b689a874681e310140c6408b82da03c419381ff02de37ac09d808a82df05b4078832703fe0d0c045c81101ee07fc1bf816d01e20c9c7b0808b1bd6082c4b388af034625cc16f87d302dd0b7e68c827918923e5a045c1ff01e20dac078816d064e07fc15f837f1ec2022c73987a30c861a6c16f408ba1c6287c798825501161aba105c1ff06d505de2cb85ce81e30dfc0ff8301074e0eb40b6817701ee03c43c4813f198a04820bbc6c90fbe0b9c6e2820b02763c8c3c490e3029e399431781771e050b9e0fc8201155636bc6848dd505ce366c317813f029e210a180c0450c620eb40ff837f15aa05b455583011ec207f47d943ad83fe456488c81ff06fe0c441d3cf61040237aa0b6c1ff1826419484a805102da46ec1f7416d83fe05b47d9837f04fe3d520b6c27506fe07fc8ac816d1ec10dae8ac896683ff0dac183909521fe07fc2aa8197198a3e9a0ffc36b060e07fc83290ff1916053a0ffd0ff060e0dac83283a5212a01441bf8cab169a04fc36483a7103a46ec0ff43a786d6029c18343a58eae029a1b5d0ff06d60e5e66283bd00f6004402283918f6205321b5ca27029e0daa1bfd04f03e50dae09f83699d6620da1b3c47d04b10d8e27c917a82ff05fc5af435d8e6e219c48580df14f10d4e45a895b01be205a175c4cb2361056626e815905d5086e1e4903904360fec61e834f1e5e246c66440a7856a029a1a5c48521410d2626f87150b610c764d683fc8577004c8d142538456186a0f7c31b033647843af40778b8e1a7a016c4a109d5009e00a8029005a0aec03b81ef004e1d8c8a340278d0a187c2fa85ed0c3a188400a802700520e84838875111ca1af43878375077217642e9862d0e5a155c1ea8533063a14f203bc02903de005401682bb0c3e17d42f6861d004e00a434289990e5a094c3b1807720e21d4447285570d7a1c3c29983730176100438f849d0922048419a885284a70054016868513321cb430e862100521ac40fe83490d86094c356857d0b8a27721a4c72d0d0a187c2fa85ed0c3a0e8483888e50aae14cc66042bb8c3a1f3a016c621157a0ef405c90bb0059091e42282d712d108562678cfc836b127487781b50c3507562668506836b182c2bb404d848e0a6c2a0868b0f3a3eb40f1804d057606d410a81d5095d046e8de918d02350ca61948f3907260de46d443478406085c6dd4343824e047488080848197063c0c580cb2315047603d80790152004408e412382460484054867e84db1d1c136433f9eb608046f2407386d60dfa01fc4030c0a137c23d85b1046643ec39287270d9e1b74670844f007e01cc1ae834886770c1c00443378a7e0db219ac12f0cad0abe05482ae864f196c4be428b8516252c4c4828d13790a2e193828b16f102fe05f850a86631884183800907420f540bc88e4865f0e541bd8de6865b121401a429d93be01ec14e826e8657001c88089df00f60cac65482cf015213241c8424d849a2632195c9df031d0c9e1478a068487090c0b84325845209ba0f3c0250022079a178c9cf05e22a5a190c0010e820dc435f8d171d31095e19088d0840f081c12b43218a4a0df41c48fe886131374849908c8607039413442f185a62e1a177c4df05c50896240822485db137c174c3ed04e10b963bb890882d3131c1d8816885c7181c4f489910a250b761b6900a85b716e439583f2844b448c37082248593166c52442c18b72089215ec5b90e5616cc2d842b789be09c2158c59b145509c627e8cdd121108963958224827b20942cd813c840f07e413840ad840e1f7405642a38b5631ba14ac1fd1f8909ee17f84dd094e05642f242778566181c0ac840721e645f42d186e70dd61be4352850f05d909a61888cda84a330741ad860904a108761a2821c84b33074128c1fb0da509364c383451305092626e89be840f1f746d841d3840e)) (q (ReplayFast.packedGroup 6 0x72c37d87010e421a4c2248abf07c62cfc2d785b1165a0b5c075885681c731ec18f8cc50c3615d4071904f16fe0afc0f081c90bb20ca4204401f803e3cba075c61b198a03ac071808284132e642e08419046a185c0b282ed0b2e2c9c2cc820915e508d6662832e81fb0c7c3f7843b063e03f4115863083f705c401481f482cb413c0fd91a702ca31ac2cb8c7282cb3314827836503f6469c1e6816507a6165c5218c2315c22d7c17d823487a710745264235890208d20b2c16518a50f362cf83cc83f7413c0fd859f166107ee82781fb12a2273c63d83d283f70d940fd82bf0066185c2f785ed209e33143cc8b13167a2cc459489fb03960fac55d8b3907c70f8c65943eb88921a3c34887210daa447c67082fb160a31e40d7807c87c701342de8c4e879b166c63441658b2e31720b1c16502c50e5e1c8861b0aea015e02b831e8723186c2ba8cc501d6020c1e284c3063644dc1cb436586ca413c12c8391079a285c2cf8bde879b16742d08a4287230e442ce8c7b18d10e4663d8be486cb413c2cc859717be0966104861683f700148278a6881d7413c30d8cc50a160c7c2d48a8081c700f418f403f8aea00fa06fca8d0b2e2a2a03fc9210b2e249201fccc506362a0418f80b7072d00ce019803f00fe037c07288f50c2e17cc06e82cd0b2e111206fc0df0066040a01fc1fb01be00cc1e68cc508d600fc57e8b0908ba2c0201fc46b01ba00cc07581fb00fe0f3466280e3109600fc42741fb81be01fc01980dd209e2c1407280e311e203ac42940df8066037430b85f1209e31dc06f8af50b322cea06fc6170be2037465f8c77090610ec01983cd0bde413c66283f301be2be42c98365167d037e2cc83e315d901fe30b85f301ba0b340198a6d0c2e17cc16689e48067185c2f980dd059a180c827861b198a15d403f8a6114d2255c52d8a6706b600cc12c8a5e8067186c2ba86170be60b342f88cc518ee10ec06f883b1e5e3784019407f8c3615d406e86170be2331403f8c7708763cbc06f8de1024204cc44140df8c2e17c463b843b1e5e33141c8407f879a037430b86030bda413c66281fb15fa2c1456c8b0306b601fc81b88e701be044c2348b01089a120422a845b0dc20bec395911e80ff01fc0fdc61b0aea185c2f980dd059a180c2f6904f198a0fac0fd8aed0b3a2c420fdc61b0aea0f3430b8603209e07ec598859d15e907ee0fd845f8f822b820fdc0e503f623bc579846b04322c9a0fdc47d06b6100c288859d068a25ac0fd82c30c650fae0729037115e23c4474844511c60d6c12cc47d068a09621e6c6170be6037416685ed0be229bc59b83cd161603942ce88f7206e2bea1e6cc77079903ae30b85f30c36331418d8a7b063e05341c8822b016e33c40cb801101d60aac3de8d0d1ef900fe07180dd007e215c18d82fb1072053201fc4df08f616ac176827107d6165c01f40df8c2e17cc06e82cd01be117c0a6883688bf185c2f980dd059a037c072814d109111761768ad888b7165c2cf8b0918f227c2226c4df09b62c2c65f8b24888b299c07288ee87230e4418d432d8f120cb43d7443f8ab61574573443396760d6c58b442992da0d144ba442385b2106e2cb8acc882f25ec209c85705b22b4a146c947051a26121a1c343109110362068ddb04023d3a206c1fd09510fe62ba8c8887e72bc42ce8b2687c316742c88af1220e2caa1d3d1c918f6023a08dc59900db165c0368ae107da12041d38b3280db165c1f9860b07c214542208ae107da12041a485a31cc24184036811a87e7082c1f1c59705da2b821f0c59715e50bb624082ec87bb2a9462d401f804a007c1a681e8846711ec1194369800e20421a9c827057e01d42ba8c7b06d10d2e2ba82970c79028e2ba80a281c30d4c07080e31159007601a801d15b50b9620384e105ca0d2a1ecc005106d0f4e2cb897a823b051c08e421986820862098cde102610f2e6a48cdf03c90f262fb8662878f34b41e2c49d0a1a141c041903f093200440cc8124868f1274235431d868e37bc1008f64816b267405a831c853b06e414e43c38e3a20cc2a043c1885e0d3a078c6cf0dca03c21ddc97307732b2c1698a64876f0d140fd416382c634ba1dac3b5122a24c21dac55d0ac224d20e3ceb3038e29621d3c5a70691016602c8171201632d427541c9a34a255c4a281cd12e9071e16c910c82df07244ea8a49038e2a72073c0591045028e843803b054229042f180b902de0ff203ac03b00ea028c0738d2b1596299416c800712e5039e01d80a301ce31ec8e540e78076027c051c07501ce0e9c05143b38b3e2512051c0a3159a001c16c8974875f25ec0038a6c874f18542f6807501ce00ec2ce835d035e42da1cec59715a50d0e56282d912d9039e0028075073a0e9c30a860d0bda165c0738c7b06862c5a073c59f00ea00ec17380e702d60a842f183f902dd0d0e2cb8c7b00fa29b40d7834316110eb63cb8968874f185430685ed1622001453383431606056c0d088ee873b2cdc30a85ed007642dc2ce81af15f50dfe2cf8a008687122426f8607025e0d0a1b5cad505aa0b64537800712f90d7656182d505b22974003896a8687123481542df94c2001c4b7419f959e08b456340a394ce0b54566407590a201d42cb885680eb028c42a885100ea211442c803b109e12c442584df00821854305885306da) (ReplayFast.packedGroup 6 0xb5c13e81c701e20afc02c804d018a426420c8207166a2c4458183ed043241f465a8518840f016407882bf009a031484c84190b2e2c5c5848219196a2be202cc2d3159a0e7416980f109ea07dc7598ad5040e2b04566913321122b3c84c8ac709020d6c15e859d158a2b0c24d8058840f0b4c0e5cacd0b3a32d456140f1857e07dc0788eb30776072c101c4c3078d072e16980f1057e07dc1dd8d2d158e3acc877860b159e2b041ad8ad501fe13843018acd02022b1426583c6820311f424540f185ae0afc078804d109e00cc16b849d10a2165c42b859f06a503c616b80f1109e0b5c0808cb518f60322080c2d70c3e209c2d09033108d03c6019849d196a0fca062c49b0065013601980ff08f203142ac9099093612740268b2714ca2c0456f8b0f03960d1460e83e10da623b43778202809b15640268419239e136c068810116062cd41f690b30b3613f457989f90de61b3c07884452119040608081cb0b2e0d142c88c1d0b3a2cfc3698af9220e1bbc47a82038a4e179c16340d193ca29b2026d0890406136c0268a5f14d2296c3a78a66809b0134570859f18f627b2026d089040607dc103878d160a2c0c288866105662ac42cf85910c4235344f8804d01a1081e8448203040e2cc415e8b36840f0d1460e86d30b3e1bbc2af8c7b13f5080e56d8b111626298457e81cb068a144420286ff0a4d031607f9099093a421c884820303ee07cc0624203947a076e26e84e1161d03160ed820303f203147a341db9f1a083410b82131e4a371c0ab8f5681ff0f4407f81c38066422458f8b25163a2b74002800b109a426424e849b161a2c6c11b8afe81ff070c4268b1d01fe2c6c0ed90ee81ff2b241e89089163e0b4c5318b250386213410385f30c1a2c3416680dd01fe09a457f4207963a2c946a18aff15ba42641a2822d1619076e2f6859d15de076c8198b1a83b7070c42685f315920b4c5318cd7034623aa0e1c2d9159103160628f8d02ae0a5201fcabd007d06fe24b803283530b3c508830482c7001c005412789b640a4203860906b6120452840fd801620da075c0050015038e2628cb28017002c093807501c615d42b9830081c7038c0058977211210ac4bd400b824e03f416a81bf038634b407580750ab2038c0d48163001611e40ed897d12de25b469d86d30d9a1bf436c8bd7224625e43ea897083b7049c16a81c31a5a01d42ba81db166a2cdc58882e50fa62c720edc12700ea1564288859716862c5c58486051a76100c10e416382c601d20e1c075092e00cc0b1ceb30aea058a0dfc12700ea03ac0df85750385071e0ed8b36838706848e541bf81d6038c0d089728353049c03a83ad0aea10620b8cacb074e2c9a075c12700ea03ac2ba80fd05aa058c03a8575083a05c42cb91c682e327fc2cf8b3482cb0dfc59b40eb81c603ac457816512ea167c63d82e682cb03ac071897d0a5225ec2d5831b047640dc2cc896a82c7106c56940fd81c6255c09380750aea27941d740e3824e07dc075805705ae07dc07181bf14ba441c53a8a6a81c70b5c09380eb0066234c0718ecf153212440d08a6481c7049c075803301c6042a075c127038d038e0939101091e45fc19a8d34819b188419d40c78752033486d40ada322141a047c60912ed011e3848b7f063100fe137804707e100ce0198005007e31ec02ed1c514cd00ce002803f14ce165c002803f1536070c01f8033000a2a6a019c00500ba00fc0198aa9011e29940d491b919c62a22047c03f04b206a202ec03f198a0014546403f80ba023c01f8209209e331458b8b0915ce2cd4219847d068a0db47f3405d811e00fc104861b0c2e17c48278cc515ce334461084eb018e42a407e83fb04ae331c0fd805d015a385c80d8ff92032080414840ad815a0e341c28e10815b3fd41c98df88017023c01f8209057e185c2f8904f0c363314573800b19a210ec8548c211c8203f41fd80c709d605040b88256801708240478cc5015a08240478ae7007e0afc019800b08d6042c1038b3480170824047861b01c62b9c01f82bf0066185c2f8904f198a03ac00581650d4e058c103cead068a2c22005cae7117e0db420080bd0456088c3868ea504e6002a0b2c0330c2e17c47628163821613240b184ba81d72b9c15f80c709d63b145c181710866402a071c08f041225ec16b8856815b2c5c42b847f1611023e01f82bf0c2e17c4827861b198a15d404780e302ca03ac22b843b184203f47208707028213ac0b881f303a602b42ec820709f503ae0b280eb01c6072c047861b0aea00fc15f80330c2e17c42358cd118f60e5c08581e11d3a35ac1c6824682cb03ac07181cb011e186c2ba803f057e059401986170be2331411a846b19a231ec08581e11d3d08d612382d710962164427859d057a211c854884881c703ac071861a81d7186c2ba8975011e0b5c428408f98f60afc30d857503c20724047839102ca413c6628ae1162203ac593408f8722186c2ba82bf02ca413c6628c7b03c2038c047859f039627b44f980eb86b612041b68f3a81c715d463d83b281a32c1c2ce81af15ed00fe07180d1007e186a068c61b01c603445708cc5209e2dfc2ba816518f62c4415f835b03c2072442884851e75038e06882091669034610480e301a2107410480e30f3e331458b8b43067a0afc0b280330c2e17bc827897b0abe)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe2cf8ae081f7002c42440f19446167c60040ed8aea0322071c1ef063d0336006800b1021030e0068810817f04a418e8968802f0c4400b40b7890206aa059c00d12d1029e85c81ba8103106483788d480fb02fc1e340798b2e2e0203bc0a919ae425c061914c80b342641ec405580aa28bc0eb875480ab0774687404d85e60642010c30721fe0e9200ec24105c10036010800d003a1b2c56c804d083201544718ae9000a2b04844909915b632d407f805920662b7c134827b01ba42545564059800a17b42fc83310c2e0524166405583d6335a026c00d08bd008600e800d000a0d8200ec00d009a296a006c02109ea0154006800b1a5a03c441b8ce721de12742ac85f10c1600cc5348a59003a298453585af17ae0b8c37e84d9031a1ca4261862b09720bfc52b858f048a29b200ec02109ea0154078800d1a5a2984005883721de182c534835b217e00740c68cb3099a132c52e8a5f08fa04d200ec00d004213d4078800b106e07dc101400d800a008402c800d19a630ea006c077003a008400681f700f201f4040885120ca425402882b50fe628242c88ca510a901f6002802100b226b203cc077003a003484a8005004234b408a81f705b2121404584970686425415a830d000a2b341a2876880ef00340108d2d000a07dc55e807b06de378403c910103721fac48380a9002a0cac0d4832110020b64470401d800a007402cc1f700f90076002800d003a029c209805903ee008424b8343060e30ec819807702ee0cfa053c1f7000a00340108497068611e402a8d2d022a181c84487d3066203fc3e58625206630ec27084ff04ae0d648d580778682146202cc005004200340fb801d092e01d43088105211214ec209805900fa01dc2ff82cb00a226b449f407d819a009c5b0407783ee003400e80750c2235ca02ccd2d0ce23b3c133401d800a0c1c0108d2d001a04540fb86170be2182c00e8cd102722dfc0458485065a214c1ad81f300f9007601086170be60014696800d022a07dc02c8342801b0084696800503ee43bc24e86cb0c1601dc0068b13160a11f40458150801b07dc010807721de17b4365849d1a5a0014006835906b6029c1838c3b0039029e0fb8077093a34b4059400d83ee008403b90ef0c1612746968005001a041405380b394f643bc2f9849d1a5a0bdc678814e814f00846968ac721de182c02a830715660db403ecde704023d72006c1f7004201dc877860b020a003203bcce7016622e424e8d2d0886322c5fc83c6801b0084877860b1a5a0db4010849d19ce07dc0068211040201dc7a885d90369003601090ef0bde1b2c24e8ce71a5a00140fb8e031b7e11f40fe81f90f1a37746d4807d212a029c1d280fb01da0fbc73681b3001a067203ec30701ae379a02ac02103ee0154002836b10b234b4877849d0d962c642f98b0b00b311f404582cc80ab01345374021809a01545378055165e00141b588590d962c2c24380211686422459e8b3721320d141288b1880ab008407181010d9601545968b0121122ca43028b2721320d14587868306cd015607181010d9602dc010805515a62b145669089068a42640cf405581c604043658059016e00840fb812716122cd4243834502622c5c24a8411011642541688673059a2afc15c82ff0b223f3459f807d00aa33a40b441278d96422484c812716622c4c5828131845e3072093d0990d96049c58182c11621049e3658cb50b3a2bac57685190459040602c80b703960b644288cb50cd5016605b802103ee03fc080841700b2422426e81a1138213ac08a812705b20894429412783ee2b3c566884306b6049c2ce806106ba0e84098836d1c09068607f80b7020201640fb834320b2081c5668843158616440d08ad1220e2382103c2d910a2211c2c888550c3a40dc0d18800822b212c16c8ac6820303fc07180210d9604545968b0121122ca43028b2721322c3c34181db0201045607186cb01fe02dc01084dd022a2b4c5848487080a416457c8b35068a283445e86cf07421bcc2cf81a309fa27fc5a588f4822b03fc07180b721121b2c84c8115158e2c4457e859120b22c54576861d03a740dc0d188e8822b101c08a8b31159e2c141178a0c822b181c240835b2246089436f8ac5076e2b32071c0b7009a00840058a59077220dc536908914d242640718a61044a03fa071ca670b3a32d452e40b7809a008400280330016299441b8a6d092a126c8448a6114be29a411b8a6680430084002804d13c900862b4804d0042108c1334059909e0b645654021a13200843058d430b8201641c589e51732165c5668b1116060b6c1348bdb1571016600280d0804307dc0f98021000a2994537805914c100862e081f70aee02dc6828f2d191616f405c8115004102de2e081f705520abc19c836d1862038c55e8157016e09b2071ce071c260fb4341405985da29a2026c059040e013459b8c7b06fd013615f805901c601340e98ae10b3a32d456b41d381e2016407180c52132081c84481d316222c0c15e8b3083a703c402c80e3018a4264103908918f6074c2cf89fa83a7167c4f982bd13e1038e103908900b20b5c15f81f7108a21440718849068a167c413829b07860a7420689c503a5038e16b807510a203c442c85592112214c4e0884b05de167442a88470c3a301481b884101c6200413b80fe840f) (ReplayFast.packedGroup 6 0xfe30b860b0be627040b6802d0c3600cc008904b220202a487f80ef233e0bdc141402b833e409200ac443001e270430b860b002218c401f401186da02f2007c83f0996004c007801101ce00544e0802b08760114830804a805720fc02484350026003c00880e7002a00ac30b405389b6172a015c9c1006617cc0158151024204cc41b8eb3234e0322025c01500a6014402580bd04de0fec2ec861300e50b862688f2f0241066e0cd81ca852b04a47ee4257833a0332104c16d04120a5412b42db801240da16cc3a1117a05f216bc4d909ba080a16ad07b0d720632169c17d08b10b3e30485c10b5611641d0817d17da138449e42c18432113a0c6c219031a094215ec57301890ae6310800d22060c9c1ea42a396261384488429d823a353214dc1b302fa0f6a14bc005033a078214ac357086d0a46789901f0946405a147cd751d82045475a4283833e0a0a144ce0b09463842141d025077509ee10c91aa84ef452c0e5419d800e002c0ce841d04d5099675c8eaf048e3afa0cec575007504f60ce8265037e09b4003841d18fe04f20cec19d04db127401940e1800a00340704265863603742678189222226b212ece1b06be367a062c0c50339096687f840084af08240b68438838306cc0be81c080830e6c020425187320102125c39f0081091e1b88040848b0dec020424186f2010211bc377008101860308040846b0e1c020422f86ea0102116c38f008108961b9804084330d6c02041f1890201020eec4870081072e25084f280db12ec03641c1897a01b20bec3b100d905b6262806c823b130c03641118c3e01b2045c00701150086003802081cf134407340b78016215a03dc3ed008100de05c83e5215e0864844817d00f6174c2ec903f120e011401b80b705d646a41fe40b787ca42bc10c908902fa01ec2e985d91172241c81f8013008a00dc0f88abd016e0034020811d06b60444240847d12922c041fa8287039504460888f74823b273c4a889b1068a11f473e40b784320034483909902a900de55e8479023a126c24a849d001a010418f80b7044a00dc1ad8154806f01047f68eed038200da0aac94b0b3e26e205bc041016e4254183832702aa05b456389ab03ba26e20b6c35b12ed055600b824d1f9102de3248283016d01ee10c80b907ca055403d800d0c2a186c2f98479120e052424e804119160b3c32483bb016e0bec193896f0692168c2ee816d05e901ee84d807a82ab05542eb831e844b2c4c4ed8349138d05560068225006618542f780b9077a004c84481f102fa241c24d849d157a010424a811d02920864857822d077e092c2c38155001a08bc1ad8d01006f10a475480371ced08be4a58595137508b68a18d2e844b02e41de800f0e360c6a10ccc7b044a086484d829c843308941168907211205f40f980b91916086455e826f0bae0f9431087cb029242541178cb507f908be24d806d2212003432483bb136a08bc6f18b12845f010426d8de3001a19241788323136108b6112861a8433089405c83e50082241c1de909b001e005430d849d00aa0862112c5d911722af4137421d808200d40bc80d70f8a173a05bc00d016e0eea10cc00d0c920eec19380b7816e25ba10bc00d02b9011e0238040842715d4066421189360332106d03b0199072e0e58fb881ff157402040b5816a03fa104c40b00d9081e525891c80e701cc0204203882a01b2100c78b00d907e6667806c83df12e4036409b86820102004c31f03de187c036861d03f2026c100820300121ea4001420383de470c0fc42018c4207f688d831a83f3188c30e862122b635240c541ef8c4617e40f7841d19ae0c7c13283cb031507be18f8293033907ae20e81ea8013187c31087a9155e00220f5c347033907761a281b880e311f4020402b80e200aa0ebc3e7008107468138040839f15d40db41cb9e66097473b41c39b2e128c6f940e181c21fea05ec0bd008106ee1da804083730c547d741b589c60744286411fa0ea2c4200dc01b023e103c21e41b3898e01b20d4d14f1a610686144828f1435067e0068326833b00140664191800e030a0c6c561008105de2b2804082630fa4020406d963a167c4fa859d0b2e01b40068b2312e20d2c577406d82ee2c74592806d07a2003458d909912e20104586809d02622bfa036cac9006601b424e8177833a2132036c06d008205dc58d818d032242646078c43211230fc15e8b2480db01040bb8b1b031a064484c8b25181e08640364191818a2fca0c6c59703862c8a0bbc177001600cc0c6848f001a204402783f6831b06340c88b24831b05dc0c641918322137c020803308f2067400688112026224c174889518f622442cf882e833b05dc005419182ee002c447418d8016221a0bbc007001a25c20b4c385008105661c0804082a70e3402041398712010209ac00d12f504a61be8040824f0e54020411587060102080c345008102d605a85af0b4a31c207fcc67039e31a205ac2a318d902ce53d8faa8083040457187cf15d21064059811515c2187407f800718f615d41fc8297075601042d18127016a1ebc31587250f8240dc1a58a5b0d422b7c55688e302b20acc8a4815315b902d630e8d4d0d160f5c05a412781fe31ec560411581662b8407f859d15ae0a5c1fc861d0c4a0f5c13740ff81fe27b2082cce7007504063da908915cd)) (q (ReplayFast.packedGroup 6 0x10c40014031805a014a001cd4d0c4a2abc053811116c2000a008c31f018a18542f8901300aa00cc002849b037e270414f82a100da0ea4649836d0af61c340d38201001600b41fd80310022099474387ff1e8501b606282a10c2a17c4019849b037e270418d9179011608043f28ecf005a0fec018806c8117031420e901300aa00cc002849b0576041c02d406d826e00440364085845e380203bc077024e08d41228df080ef01dc6fd82471c0d01f603e80850116026411682891b3102667f784a31e15022e0938235038502160428127046a37e2042ce11045a3fd203ec25d025604e41484077827204a47f5405380a6019a036cff5203e08b4708405580aa056a035cdd304f2370a033c0671bf238441238e0480cf019c09c81291fd1019e7fa82372009015603384d30066001424d81bf138217dc08880cd087a00b4255870d00a9019e2698033000a126c0df89c10c4a044401680cd09561fd402ac72300a7002c008404580f604c44d2402b801600860068007008a008484c881080430014006807d000e1a340038005008a2704010830700a6015401582b9001a40dc31283c1050e04ec6f24055998a0116045806d010a1b2c03b8cf102260014006805300fa001c01582b9008a02cc1b68099028a019c8a190370e2e0152033c06d06da0114015805300ce37947e581291f91019e03680a50056014c059836d000e02fc0428077008a02640a282d10332001415c86cb19e2044c006807d00ce0a1c878903700a9019e1b680070aee030c143405580a601f40038d1300d622dc46185e91169011604286cb00ee01140f48124808b01b45bf8007000a00ac15c80a5010a1b2c03b8cf1135e0034029807d01520664060834f018e02fc061821f054e189402a81b31cc2019c02283ef0d3a3d8a063c6cb17ba0d3a061c02b0bbe16fc0e080671bda0a547eb40c180da2dfc01580a500a601f400381190aee02fa036c0a5010a1b2c03b8cf1000a0034029807d000e4224059819902320abc06080c3069e01b40338f6304e63ed2061c005001a014c03e800703723f2c7e784f91315030603b80b30332021484480a50d9633c4002807d000e0abc006824d050e444c033806d8366070403685bb079102ce0598076810b01dc0068053000e20448bf808481670494647916480ef001c006807710221b2c03e802b0166052a03bc05300ed029e0c98d2e814b001c053408b800a022a008c011222a227a008c4e1002101f6029807c813302640528de702a63f52052c225046e37aa04ccfcd1bca05647e4407d9a5a00ac002807d21de182c24e8021060e00342f686cb000e40cc1a782871f9a37940ac836d1f9101f603e808b80420c1a042c0850246026203ecd2d032201f4166825b010901f60c88d2d22fe01de01581a4808b426416880dd0d960112033c00700ce09244db4067800e136c27089cc8057001c01580b900cd00ae0d68007157a00ac85e80f7191601dc0c3402b800e00ac033cc8b00ce0ef2015d099005501ae0028021060e001c0678d13001a22ea015c0a9000e00ac45f81cb023a0f1a015c07d0d96001c002850b00d600ac580800d011601c44db402b800a00841838007005501ae03e806b015202940a68125004a267a03ec0a902920b340a48007157a00140108307060a014c689800700e70034457405380420014003819e80430084039909b00a501ce03e80730d964254059c0dd008901ce039800d000a001c233407d80420412039d09700a7008403a4051a1ce24e41fd404b8ade33141b640218096008484a82b5061a426484a800702860ad41868cf10165012e010804b00a6053c01082b5059642540288005000e40fc03e4053a12a012c365802101ba185c30680448097008400681ad027e0da2010d09501ba0ad4002861100960304010404b892a43bc24d804480430014003800d12ce0ad416581ad06d204ec09783150622360401081a4808b00340028007057e25f44b382df12e609a44b64035801e45fc50c8438801f003c30d401580660c1c01a90251832165c60f401189ba2222007c01509a21b2c022804b0aea185c2f8800f00220d4421a81e317660542025d051008a185c2f88011086a134c26881510c7e00f4192404582da132c4e08033008a012c0168053159600cc4e08ac702da132c26884db03e201cc309836d170e0864805407380660fec039901a80a727040b684cb005a00cc26880c700a60fec15480c303ae039c80d8fc103e20a2a073c4dd0301014e06389c102da132c01686cb09a2184c1b681e100a6072479e8f4502b209046d880371e85014e26e8052818f132c36580330775030e57c80330552030c0d0828c818701ec2cd8fbf03e2284a039c1d700f62dd2025c4d102d5011626881ce807f005c1129158802b134400a81cf007e185c2f8843b138245fc8808044807f10d400a86170be60b3410984d1036d005601f843503be005201fccc30021005626889c1085a10d461e800f05c200540f282290aea04cc064401589a210b400789c105c210d4063813301da0332008c9c119a239048548015007e186c5e380110c7e08a4084403fa34e0fea00ad0a908763904007801504c62704019861b207e0bf413783f10d9645fc0224015886e334421d8e41007e0052022c13f018500fe4e0803f0d9606b48bf813f0321) (ReplayFast.packedGroup 6 0x15402b91cd166a1854301804d083a0014019847901f2338408086cd1d621b64122836280af01340528b2c80ab0134052807b0119014e8df804c804b0c7c02681f7004a01ec00880050542014c0728b0880a701340fb8025000601ec47a404d80420334006826d12e601340068037000600440198479000a25b44be8977115e023c26f8219210a30aa026c00d213225ba022c4df058100de8099089026a165c8098029801a25d2012c13d00060044002830f16020394481401b801a00840128037003600a401280450bb20c5c17d8037003631ec1f28021016600840018011006611e40028155009a06ac5808ab70d8a06f445d404d80060044461898105660132022c021004a31ec01b801b03c242241f2804503e6083c029826d00e9014e30a860d18f60044019847902ce055402680530f3606aa029c011006611e4010800516021b14163404d802200cc23c8021000a05bc16389b2808b000c0394037804a31fc01b4025804200941368256805f344c13f817a804b04646974013804200140098025021d00a684c80cc803b002c44c40098c0a181c589400380060c7c00e8009022e00a41fd8009063e007408b802902ae000c006802f12f6011401081e11f520084005800d02e6095412f806b010e398c13c8e6e805f0c7c0048157003a045c014804d21320084005800d02e6001418790130526089c1b6835500ee00bc6fa80851c2500be029802f1d05014e09481151d1200be01783a2809b008400280cd044e42da014c021000a09b410a4009863e008402a8293019a014c02a831f00120c6c84c802904c218940c181850296065c06982f91a5d00a6019831b00aa014c0268145000600740f5831f052605cc0068005069e0fec1878028809b063c0c3814b009a2332029c31f00aa0a64149831b0066015c2b58abd077a014c0c7809505e62332014c97b050e01140144055800600740db40299bea3b840968f34803b441c26a831f06360084002802900aa032c85b801d0442018c08891110ec606245c180d480c700748098029000a00cc02a849f0c1a24e40fe910709aa008400281890a3e2e8a014c01d01c60c6c031819309aa07e40198785029209b400181192026441c18f800500ce08840fa8029103e035403e40678066135418d80630f0a05240c9818b003a404c84c836d04da000c08c80e300d20f3c0338625054608ec34285330d8101a601984d50636018c3c281490de20c7a031c9391a5d007626a82db063e000c49782ab012242b2001c021003a13540499037019a0c6c04b8002803b00840058021003a018c05180cc80c7426463f8061801a25ba00ecc7b0039014e55e9120803b00742ba8216803b110400e8c7b18fe42240f9802103c2014c107815c80a70c7c152831b18fe18542f981a900662af40a48063015d007663d908900420014019849f033a133c14b81f31022032c107401180a600840308c7f01be0084036826d14ca00440308c7f0102404c002803308f200740348a8514fe0b545414069804201b41368a65003a01848098005006611e42cc8a891542182410c91ab09be2aa2030c00d002200844ac859d12bd00760088021000a00741894055833a009e01080cc80230084008910714d6163c01380210022441c5358c7f11b5009e008806d012e0c6c26a90370007009c85a800280230154010801121122a6c2e08011202601540298021153a01a404c8a648023022c030805500a600cc23c802115162a5c54e80c114ca09b420e80108117018402a802118f62a6a034c26d0021018602a8021000a2a1c02a805300420014045833d017e2a2c46b8a9713ce2a74034821918fe029c532826d027a13340858060814f100c01984790042137c8bd85950db61b7453586cf0dca1bd40538420817f0154029803308f2008405f80a514ca2a2c54d8a97153a030603d82b6817f008400681ec814f13f40ba83e50535022e010808b014e2994059c26d0199018641b8a8b12be2a5c320836d00c208646b840a780aa014c019847900422a2c54b8a9d00d20162045c021014a022c53240a584da0672045c05501160294029803308f200845478aa9154601ec16a40a580aa014c01080999516046c54d408b80a600842ba81ff15162a746538a650b4608ca02ac05518fe0084006895680db008407e4011899a004202ac597004200ac41b826d14ca0014029803308f22a3454484030202107c2c886cd14d61c8402a8cb303662aa45fd82d903b10156010800515120404019847900a62a34201841f0da61bf402a8aa10c1208642888535050214da02cc4df04f501560108559087e05dc8438aa080230084002810b0c4a190400840538042002c02c401980f609c2008c00501c216b2002c033002210bc00c8cb318f62a4c0198005093605fc066401980660044002849b0032093c00580cd003609aa00cc033000a126c066801900aa00cc24d816300a620d202ac5c10066126c075826a80330014005801900a715d485140198066126c00c4031804a079c02d401ba02608f2008c0330936004400d87ef063d006e0088033093606fc4e08053018a15d401883fb023213443f2801b0bee3b3c019849b035e0322018c011018a15d40298201057a00cc02a8005093606fc4e080310486232c19b823f09a21ada029c31b00660154002849b0282))) (q (q (ReplayFast.packedGroup 6 0x660008b86802b0004569401380022e12008c00115a9001e0038b030b221674583910715d5001e00388e680070044001802f00262c2c04e81c68027000c00a80110c8e2c241fc8012802b0044017849b013a003c00c80150bf610e433c8638803300bc24d800f00460f7c00c4015802200bc04e801501d10066017849b001e006487785f111610066017849b00220824102801b138200b40ed8011005e406c8028159044a38443c78ff4802b00bc24d834d002200bc24d800f040a027431c82d30a1a004400c802f013a18e424d82050036270401681db203640140ac86831c2207c411182290362005200ccc63005d0046000802f0042000c002849b001e004428683ba802300040108033000600144e080610c9207c418881aa80070034010800312ae00441fc805c802300840688003802201040014011a02600640178003009a1274038804f167a2cdc0808010809f01c42cb8b3101822c9a026c019000601c4220836d200608641054019800601041978003005e34b45ec8b990b82163c2cb8b2716622ccc0ee801905ae03a2020c00d0855000e0068041009a25ec001896e809b0104026800307f22c442cf89f2809b00bc0209099162d01060388403006600bc006804119ce01340278b43165a181c13484df058613f437986cf0cbe41ec2918b34809f00bc67383f9013e01c42ed85a306920592026c001005e339c006802112f619241dd906d069101060388559009a25ec8448975008225da026c55900e215d42b98b3b166a0106080821920f61ae41284033800201340178041092a00cc563404d801a000430590a512cd01068278cc500020104563836d2006086456740418002010402689c11a5a2b140ee8079170901360008ac700e22b14007850d000207c45654041800200bc00680212112000c5638033234e01040f880710776057c562404180022b1c4c7821920062dfc00d824d1fe500ce000847909362b14566810120f61b4c35d803101fe0742018c001159d00be01080cd004a00ae2ba8074804b00ac13e401d80020084324401b801e27045bf8332800f001c0008b0103462b12009c7d11605001e002800701b2040a003c00701f50016006896c80070084306909904190006001804d014a00140008033009e0084009800b1149004e002804d00660294000804f0006167c015841d1069000e2cb8001006e004c001802b1141004e000804d014a008403d801c8007000c000804d014a0014010877d1732004c019849f009e163c00e803308f20c2400c84d90056228c10180c88027165c0028b02802341ec36986bb0b2e063403d8c588003014c000801102022cd4000801102020154026841d21320b241588037006611e4060881a80230154026841d213200140098011144a167c6014011800a004400d4013800a0134029841d01e10006026841d00a6001400080f1000a013420e80012132004c00dc59b1439004e02a8001000a013420e805301e600460028037006611e4060859b1441000602a804d083a014c84c8037000600cc23c8001002618543018011003624ec49280591281006e001807b0036166c464401b806e000c019847905aa166c467401180aa000400986150c06013420e8053213200dc008803308f245bc36786f3003601ec2cd84fd13e6137c500401b96862cec02c8b168027014c84c8037002200cc23c85590026039432e84250bce149c59b8b111662030459a40138ab2014c84c8005006e000c0198479002624ec00d8206802700dc001803308f201ec2cb8931126e0adc490400180aa013420e8053213200dc0018011006611e401080010026156446c80f500371b4c36686bb0db201fc201860904320944227807b17a1004e00081c500a600dc0018011006611e4162842700621b4c02d86bb00be00940dd824a80030044019847922de1b4c35d80e500aa013420e8053213200dc02080570c06002430a800100f6018a000c559038a01340528037000600cc23c824b00be00bc000814b1dc2004c88e82210a8e3b341408ee48003014c84c804d014a00cc0a28cf11d56000400d83fb07ae3532017c04d083a426401b8003004200140f4881f101e44740a5829f044233c43d88d8d005d01060198479002245bc36986bb0d9a1c840898067038a01ac02d805f00820154026841d213201a408f405b809a00dc001814b0026016a035c113002200cc23c916f0da618ec35d81c500aa013420e8053213200dc00185590496094402f814b002644741428069162647342cb85d10b5630a2034c6cf0de600cc23c844b09f9019e0088055009a1074029909900f6473418d82fb223e018e52a81cd18e1015e008803308f245bc36686d900aa013420e80532132018c201805708a5018e8e685970561015e01b8011006611e420184510432137c52781cd18d500c60198145028e42640268037000a08c402d803103f6207c03b4055809a107402680a500a60232018c14b213200dc018828f1d8235d45bf822d1d5500c6026841d2132014c052803700420464018812480a731fc02640258066052484c804d004a014c63f86150c06013420e8005014a00dc019847900aa018c02b833d16fe47340338c0118d21a9c13d4067968618543018005006e00cc23c84df00ce03fc12291ab180d019e75d859f04322932031c04d083a) (ReplayFast.packedGroup 5 0x3314827861b009617cc00a80cd001e0f1200bd00b002e01040338fd4802f09dc14e40158022018410c800d00d207c426f900b007a13c47ea819505ee019a009c00104710046006897680070074000ccc5000601540008bc70c2e17bc0088003178e00c2008c0110b2e163c03182cf00ad000e8d3801500b6004c00181611a9a010200accc5178e469c1b6801522b2005c0168033190a1acc22391ce8067004c001802d01722f1c1b68015002e00048d38033080243bc2f885ef006a10dc10d8459007e3534035403f8b7a036c2cb80b4806b469c00a807f22b100ce016806f0026000c5e3836d002a00fc8d38021001e185c2f98065037201b417b805119e241340a6402d8026000c8d3802d010641a40548b6d023100b600a9159000200b401980352322075422b4033a2b22f1c1b68017027e02c422386b2805b004c00191a7232e3e9c09f80c8802b004c0018bc7234e02ec00a91970b7a1dc430b85ef0d6d005612980010026000c8d3802d023241a47d38014805b00042668507010602b400ac13f04cd00060098003234e008400a80b70002186c6968b17005a01e401991590456020c83487bb0a0d00ce8d380010026000c020805b146a0ffa016c021234e02dc00090ef0bda01ca000c021234e02dc00a80130006046400089c112fe41a2000c001165a2c240ee80a122b100568d38014802733141f28bc7234e004c016850b0a1a186c271836d001e047405e91cf045601e40cd807522b2013c03b402d805a0204596402d805a021c1f2807b162e08640f884df007a00cc1888014807b022416e403386da01d2009c3e5178e469c0da8013010a00b6594801f80f62cea009d1a707ca06d45e3807d16fe004c00f8fd50066011c110802c806722cc016c27f1ee9007e8d38bc707ca06d45bf802100fa004c02c801f0082016c53d802d011200cc2de803d009222cc055900b0e6a403c8068f7509f214bc1ee40139f7a0c5400985bd201d004e7de83e50b92004c27c8275201602247ea407d80fa473a043cb2f00f62d0a042c219239d020603d838a80ff01e48e7407d83e2472a03cc071020501de13a8fba80eb01d47ea8fdb048e3f3203ac0751fa608947e5407582d209047e44059801602dc41b807b00b101ce007862480bb136c2708b2e80a70174080805e809f014c080809b009d0006000825880db000410e406b800205e2034c0010775019e000832680c70004086405f8002173a02ec00101ad016e00090fe80b30004695405780022e2202ac001158d014e0008ac4809f00045b9404d80022412020c001060d00ce00082ac805b00041854023800229ca00dc00114e1)) (q (ReplayFast.packedGroup 4 0x1423c801100aa004c0b8857509be0054080804f0032086443e917b0d9e1b84615872b009a447c49c805e802b15d40214013800211e40108a650046006c26f8219020246aa008c001005e001c0088101000a1254001803708f2004c587907b0da6167c35d89f716521a0c1fc80ff07ca0942009c001005e001c0088101001600142ba849508f2010c2ce8aed00160044000802f092a11e400380050aea0404021903b0bda074a008c007006e002c000802f092a0024001800f08f200845888b31164e299c10c84df060646ac8bd88ef01361b84579872b1272014c88f4007800e003e000849b000a00ac000849b0049002e010800b000a00040078013002240ec3068b18802730a424a88a6802300e424a85971865003e000800f09362162007c00f043218240018005000211e459b8b0b020216742cb859123562bec5a18b4109b201740be903b036617c40f7400f806e2cf2006cc9f20f5001600080210422000c0008479004200340668069000a00a424a810100c241ec20186cd0db2165c4bd9089003a004404780448007000424e803b000615d4000849d0049000e000849d004d0006662800300020084827800d00c20044009861b0096185c01482190be60054007800500e2040400b8fe709b214141a7400f8026185c01080010006) (q (ReplayFast.packedGroup 1 0xdc000802f092a00248e5800108f2137c00680c1043246ac0808b34801b2cc400084790202007c0064005800e00dc0058001005e12540048003001e) (ReplayFast.packedGroup 0 0x200bc24a8005239e000c0058005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29965 : (runProg 6 (evenMask 217) (s29965,get4 s29965 0) p29965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h124 h127 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s29965 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4736 u27 27) u91 91),Z7821,(R u1 Z5 1)⟩,⟨(R u28 Z978 28),(R (R (R Z5221 u27 27) u91 91) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5776 u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6864,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4862 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5367 u114 114),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2247,Z5980,Z2247,Z2247⟩,⟨Z3495,Z7015,Z3495,Z3495⟩⟩,⟨⟨Z483,(R Z4979 u100 100),Z483,Z483⟩,⟨(R u23 Z1568 23),(R (R Z5466 u27 27) u91 91),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2485,Z6424,Z2485,Z2485⟩,⟨Z3783,Z7326,Z3783,Z3783⟩⟩,⟨⟨Z685,(R Z5114 u127 127),Z685,Z685⟩,⟨Z1827,(R Z5632 u114 114),Z1827,Z1827⟩,⟨Z2761,Z6753,Z2761,Z2761⟩,⟨(R (R Z4318 u27 27) u91 91),Z7621,(R (R Z4318 u27 27) u91 91),(R (R Z4318 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4764,Z7847,(R u65 Z29 65)⟩,⟨Z1003,Z5272,Z1003,Z1003⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5801 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6884,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z296,(R Z4889 u114 114),Z296,Z296⟩,⟨Z1226,Z5409,Z1226,Z1226⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨Z3591,Z7101,Z3591,Z3591⟩⟩,⟨⟨(R Z543 u91 91),(R Z5023 u114 114),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1659,(R (R Z5484 u27 27) u91 91),Z1659,Z1659⟩,⟨Z2564,Z6500,Z2564,Z2564⟩,⟨Z3880,Z7496,Z3880,Z3880⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z5137 u100 100) u127 127),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1871,(R (R Z5662 u100 100) u127 127),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6793,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R (R (R Z4366 u27 27) u91 91) u127 127),Z7671,(R (R (R Z4366 u27 27) u91 91) u127 127),(R (R (R Z4366 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4799 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1038 23),(R Z5297 u127 127),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2189,(R Z5824 u114 114),Z2189,Z2189⟩,⟨Z3353,Z6909,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),Z4918,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1290 28),(R (R (R Z5431 u27 27) u91 91) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2347,Z6200,Z2347,Z2347⟩,⟨Z3670,Z7165,Z3670,Z3670⟩⟩,⟨⟨(R u28 Z566 28),(R Z5055 u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1723,(R (R (R Z5505 u27 27) u91 91) u127 127),Z1723,Z1723⟩,⟨Z2646,Z6632,Z2646,Z2646⟩,⟨Z4006,Z7557,Z4006,Z4006⟩⟩,⟨⟨(R u65 Z856 65),Z5165,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z5689 u100 100),Z1925,Z1925⟩,⟨Z2878,Z6812,Z2878,Z2878⟩,⟨Z4542,Z7724,Z4542,Z4542⟩⟩⟩,⟨⟨⟨Z161,(R Z4826 u100 100),Z161,Z161⟩,⟨Z1105,(R (R Z5318 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2224,Z5847,Z2224,Z2224⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩,⟨⟨Z453,(R (R Z4953 u27 27) u91 91),Z453,Z453⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R (R (R Z5448 u27 27) u91 91) u100 100) u114 114),(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨Z2413,Z6284,Z2413,Z2413⟩,⟨Z3722,Z7267,Z3722,Z3722⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5085,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5578,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2672,Z6723,Z2672,Z2672⟩,⟨Z4154,Z7601,Z4154,Z4154⟩⟩,⟨⟨(R Z912 u114 114),(R (R Z5193 u27 27) u91 91),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1975 u118 118),(R Z5739 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2929 u128 128),Z6837,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨(R Z4646 u127 127),Z7791,(R Z4646 u127 127),(R Z4646 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4746,Z7826,(R u1 Z17 1)⟩,⟨Z982,(R Z5248 u100 100),Z982,Z982⟩,⟨(R u121 Z2112 121),(R Z5782 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z6868,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),Z4869,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1193,Z5379,Z1193,Z1193⟩,⟨Z2255,Z6000,Z2255,Z2255⟩,⟨Z3519,Z7029,Z3519,Z3519⟩⟩,⟨⟨Z488,Z4987,Z488,Z488⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5470 u27 27) u91 91),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6444,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3823,Z7370,Z3823,Z3823⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5118,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1831,(R Z5639 u114 114),Z1831,Z1831⟩,⟨(R Z2769 u118 118),Z6759,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨(R (R Z4326 u27 27) u91 91),Z7625,(R (R Z4326 u27 27) u91 91),(R (R Z4326 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4772 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1012,Z5278,Z1012,Z1012⟩,⟨Z2163,(R (R Z5806 u114 114) u127 127),Z2163,Z2163⟩,⟨(R (R Z3232 u61 61) u64 64),Z6889,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4894,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1230 u87 87),(R Z5416 u127 127),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6092,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3620,Z7145,Z3620,Z3620⟩⟩,⟨⟨(R u16 Z547 16),(R Z5036 u114 114),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1689 65),(R (R Z5489 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6524,Z2613,Z2613⟩,⟨Z3884,Z7500,Z3884,Z3884⟩⟩,⟨⟨(R u16 (R (R Z780 u8 8) u15 15) 16),Z5145,(R u16 (R (R Z780 u8 8) u15 15) 16),(R u16 (R (R Z780 u8 8) u15 15) 16)⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5668 u100 100),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u23 Z2829 23),Z6799,(R u23 Z2829 23),(R u23 Z2829 23)⟩,⟨(R Z4418 u127 127),Z7675,(R Z4418 u127 127),(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4803 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,(R (R Z5302 u114 114) u127 127),Z1067,Z1067⟩,⟨Z2204,Z5829,Z2204,Z2204⟩,⟨Z3372,Z6923,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),Z4928,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5435 u27 27) u91 91),Z1322,Z1322⟩,⟨(R u126 Z2384 126),Z6224,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3694,Z7172,Z3694,Z3694⟩⟩,⟨⟨Z587,Z5063,Z587,Z587⟩,⟨Z1735,(R Z5520 u127 127),Z1735,Z1735⟩,⟨Z2652,Z6652,Z2652,Z2652⟩,⟨Z4022,Z7572,Z4022,Z4022⟩⟩,⟨⟨Z877,Z5174,Z877,Z877⟩,⟨Z1951,(R (R Z5695 u100 100) u114 114),Z1951,Z1951⟩,⟨Z2888,Z6816,Z2888,Z2888⟩,⟨(R Z4566 u114 114),Z7769,(R Z4566 u114 114),(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),(R Z4840 u100 100),(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5322 u27 27) u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2233,(R Z5854 u114 114),Z2233,Z2233⟩,⟨Z3443,Z6969,Z3443,Z3443⟩⟩,⟨⟨Z464,(R (R Z4957 u27 27) u91 91),Z464,Z464⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2440,Z6360,Z2440,Z2440⟩,⟨Z3739,Z7275,Z3739,Z3739⟩⟩,⟨⟨Z646,(R (R (R Z5090 u27 27) u91 91) u100 100),Z646,Z646⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5587 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2685,Z6731,Z2685,Z2685⟩,⟨Z4172,Z7606,Z4172,Z4172⟩⟩,⟨⟨(R Z916 u114 114),Z5204,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2042,Z5753,Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z6851,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4670 u127 127),Z7800,(R Z4670 u127 127),(R Z4670 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4753 u27 27) u91 91),Z7830,(R u65 Z21 65)⟩,⟨(R u28 Z987 28),(R (R Z5257 u100 100) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2121 121),Z5791,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3105 124),Z6875,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z288,(R Z4877 u114 114),Z288,Z288⟩,⟨(R Z1208 u8 8),Z5393,(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨(R u124 Z2274 124),Z6016,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3569,Z7055,Z3569,Z3569⟩⟩,⟨⟨Z492,(R Z4995 u100 100),Z492,Z492⟩,⟨(R u28 (R u16 Z1612 16) 28),(R (R (R Z5475 u27 27) u91 91) u114 114),(R u28 (R u16 Z1612 16) 28),(R u28 (R u16 Z1612 16) 28)⟩,⟨(R u57 Z2509 57),Z6464,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3837,Z7381,Z3837,Z3837⟩⟩,⟨⟨(R u71 Z742 71),(R Z5126 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,(R Z5653 u100 100),Z1835,Z1835⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6765,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R (R Z4342 u27 27) u91 91),Z7632,(R (R Z4342 u27 27) u91 91),(R (R Z4342 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4778 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1020 u92 92),(R Z5284 u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2175,(R Z5813 u127 127),Z2175,Z2175⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),Z4908,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z5421 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2332,Z6124,Z2332,Z2332⟩,⟨Z3645,Z7150,Z3645,Z3645⟩⟩,⟨⟨(R u28 Z554 28),(R Z5042 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1698 65),(R (R (R Z5494 u27 27) u91 91) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6580,Z2623,Z2623⟩,⟨Z3976,Z7535,Z3976,Z3976⟩⟩,⟨⟨(R u65 Z840 65),Z5152,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1905,(R Z5673 u100 100),Z1905,Z1905⟩,⟨(R u23 Z2840 23),Z6803,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R Z4486 u100 100),Z7698,(R Z4486 u100 100),(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4807 u27 27) u91 91) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,Z5307,Z1074,Z1074⟩,⟨Z2212,(R Z5836 u127 127),Z2212,Z2212⟩,⟨Z3412,Z6928,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z424 65),Z4933,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5439 u27 27) u91 91),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),Z6244,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3710,Z7221,Z3710,Z3710⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5068,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5551,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2660,Z6684,Z2660,Z2660⟩,⟨(R Z4046 u127 127),Z7581,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨Z887,(R Z5179 u114 114),Z887,Z887⟩,⟨Z1959,(R (R Z5701 u100 100) u127 127),Z1959,Z1959⟩,⟨(R Z2903 u64 64),Z6823,(R Z2903 u64 64),(R Z2903 u64 64)⟩,⟨Z4594,Z7774,Z4594,Z4594⟩⟩⟩,⟨⟨⟨Z184,(R Z4845 u100 100),Z184,Z184⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5346 u114 114),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2238,(R (R Z5861 u114 114) u127 127),Z2238,Z2238⟩,⟨Z3454,Z7002,Z3454,Z3454⟩⟩,⟨⟨Z472,(R (R Z4961 u27 27) u91 91),Z472,Z472⟩,⟨Z1485,(R (R Z5457 u27 27) u91 91),Z1485,Z1485⟩,⟨(R (R Z2452 u103 103) u127 127),Z6380,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3758,Z7284,Z3758,Z3758⟩⟩,⟨⟨Z651,(R (R Z5094 u27 27) u91 91),Z651,Z651⟩,⟨Z1819,(R Z5594 u100 100),Z1819,Z1819⟩,⟨Z2699,Z6741,Z2699,Z2699⟩,⟨Z4214,Z7612,Z4214,Z4214⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5212 u27 27) u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5761,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u121 Z2956 121),Z6856,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4684 u114 114),Z7806,(R Z4684 u114 114),(R Z4684 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4759,Z7837,(R u65 Z25 65)⟩,⟨Z997,Z5264,Z997,Z997⟩,⟨(R u121 Z2128 121),(R Z5796 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6879,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z292,(R Z4883 u114 114),Z292,Z292⟩,⟨Z1222,(R Z5404 u114 114),Z1222,Z1222⟩,⟨Z2281,Z6032,Z2281,Z2281⟩,⟨Z3583,Z7063,Z3583,Z3583⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),Z5008,(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5480 u27 27) u91 91) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6480,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,Z7490,Z3861,Z3861⟩⟩,⟨⟨(R u71 Z749 71),(R Z5130 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1839,(R (R Z5657 u100 100) u114 114),Z1839,Z1839⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6774,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨(R (R Z4352 u27 27) u91 91),Z7659,(R (R Z4352 u27 27) u91 91),(R (R Z4352 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4787 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1025 23),(R Z5291 u127 127),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R Z2185 u122 122),Z5819,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z367 71),Z4913,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2342,Z6180,Z2342,Z2342⟩,⟨Z3653,Z7155,Z3653,Z3653⟩⟩,⟨⟨(R u28 Z562 28),Z5047,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1704 65),(R (R Z5499 u27 27) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z6596,Z2642,Z2642⟩,⟨(R (R Z3990 u27 27) u91 91),Z7547,(R (R Z3990 u27 27) u91 91),(R (R Z3990 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5159 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u103 103),(R Z5680 u100 100),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6807,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨(R Z4502 u100 100),Z7705,(R Z4502 u100 100),(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4812 u27 27) u91 91) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5314 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2219,(R (R Z5842 u114 114) u127 127),Z2219,Z2219⟩,⟨Z3418,Z6952,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z431 65),Z4947,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1411 28),(R (R (R Z5444 u27 27) u91 91) u100 100),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2401,Z6268,Z2401,Z2401⟩,⟨Z3716,Z7239,Z3716,Z3716⟩⟩,⟨⟨Z609,Z5077,Z609,Z609⟩,⟨Z1765,Z5562,Z1765,Z1765⟩,⟨Z2666,Z6714,Z2666,Z2666⟩,⟨(R (R Z4130 u27 27) u91 91),Z7586,(R (R Z4130 u27 27) u91 91),(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨Z901,Z5184,Z901,Z901⟩,⟨Z1968,(R Z5711 u114 114),Z1968,Z1968⟩,⟨Z2923,Z6828,Z2923,Z2923⟩,⟨(R Z4618 u127 127),Z7780,(R Z4618 u127 127),(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4855,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5353 u100 100),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨Z3472,Z7010,Z3472,Z3472⟩⟩,⟨⟨Z479,Z4969,Z479,Z479⟩,⟨(R Z1498 u94 94),(R (R Z5461 u27 27) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u16 Z2463 16),Z6404,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3763,Z7291,Z3763,Z3763⟩⟩,⟨⟨Z657,(R (R Z5098 u27 27) u91 91),Z657,Z657⟩,⟨Z1823,Z5622,Z1823,Z1823⟩,⟨Z2719,Z6745,Z2719,Z2719⟩,⟨(R (R Z4254 u27 27) u91 91),Z7616,(R (R Z4254 u27 27) u91 91),(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨(R u28 Z972 28),(R (R (R Z5216 u27 27) u91 91) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2072,Z5769,Z2072,Z2072⟩,⟨(R u121 Z2960 121),Z6860,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4720 u127 127),Z7812,(R Z4720 u127 127),(R Z4720 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4739 u100 100),Z7823,(R u1 Z6 1)⟩,⟨(R u28 Z979 28),Z5222,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u57 Z2086 57),(R (R Z5778 u114 114) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6865,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4865,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5368,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2249,Z5984,Z2249,Z2249⟩,⟨Z3503,Z7017,Z3503,Z3503⟩⟩,⟨⟨Z485,Z4984,Z485,Z485⟩,⟨Z1582,(R (R (R Z5467 u27 27) u91 91) u114 114),Z1582,Z1582⟩,⟨Z2491,Z6428,Z2491,Z2491⟩,⟨Z3789,Z7328,Z3789,Z3789⟩⟩,⟨⟨Z687,(R Z5115 u100 100),Z687,Z687⟩,⟨Z1828,Z5634,Z1828,Z1828⟩,⟨Z2764,Z6755,Z2764,Z2764⟩,⟨(R (R Z4320 u27 27) u91 91),Z7622,(R (R Z4320 u27 27) u91 91),(R (R Z4320 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4767 u127 127),Z7850,(R u65 Z30 65)⟩,⟨Z1006,Z5274,Z1006,Z1006⟩,⟨(R Z2160 u58 58),(R Z5802 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3198 126),Z6885,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z298,(R Z4890 u114 114),Z298,Z298⟩,⟨Z1227,(R Z5411 u127 127),Z1227,Z1227⟩,⟨Z2310,Z6060,Z2310,Z2310⟩,⟨Z3593,Z7112,Z3593,Z3593⟩⟩,⟨⟨(R Z544 u91 91),Z5025,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z5485 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2566 54),Z6508,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3881,Z7497,Z3881,Z3881⟩⟩,⟨⟨(R u16 Z774 16),Z5138,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1879,(R Z5663 u100 100),Z1879,Z1879⟩,⟨Z2825,Z6794,Z2825,Z2825⟩,⟨(R (R (R Z4368 u27 27) u91 91) u127 127),Z7672,(R (R (R Z4368 u27 27) u91 91) u127 127),(R (R (R Z4368 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4800 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1048 u5 5),(R Z5298 u114 114),(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z2194,(R Z5825 u114 114),Z2194,Z2194⟩,⟨Z3355,Z6911,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R Z4920 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1291 28),(R (R Z5432 u27 27) u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2377 126),Z6208,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3689,Z7166,Z3689,Z3689⟩⟩,⟨⟨Z574,Z5057,Z574,Z574⟩,⟨Z1724,(R (R (R Z5507 u27 27) u91 91) u127 127),Z1724,Z1724⟩,⟨Z2647,Z6636,Z2647,Z2647⟩,⟨Z4010,Z7558,Z4010,Z4010⟩⟩,⟨⟨Z859,Z5168,Z859,Z859⟩,⟨Z1928,(R (R Z5692 u100 100) u127 127),Z1928,Z1928⟩,⟨(R u54 Z2881 54),Z6813,(R u54 Z2881 54),(R u54 Z2881 54)⟩,⟨(R Z4550 u127 127),Z7725,(R Z4550 u127 127),(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),(R Z4832 u114 114),(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨Z1108,(R (R Z5319 u27 27) u91 91),Z1108,Z1108⟩,⟨Z2225,(R Z5849 u127 127),Z2225,Z2225⟩,⟨Z3428,Z6966,Z3428,Z3428⟩⟩,⟨⟨Z456,(R (R (R Z4954 u27 27) u91 91) u100 100),Z456,Z456⟩,⟨(R (R u28 Z1420 28) u60 60),(R (R (R Z5449 u27 27) u91 91) u100 100),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6292,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3733,Z7270,Z3733,Z3733⟩⟩,⟨⟨Z629,(R Z5087 u127 127),Z629,Z629⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5580 u127 127),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2676,Z6724,Z2676,Z2676⟩,⟨Z4162,Z7602,Z4162,Z4162⟩⟩,⟨⟨(R Z913 u114 114),Z5198,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1976 u118 118),(R Z5740 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6838,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨(R Z4650 u114 114),Z7795,(R Z4650 u114 114),(R Z4650 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4747,Z7827,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u28 Z984 28),(R (R Z5252 u100 100) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2115 121),Z5783,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6869,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4870 u114 114),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1195,(R Z5384 u114 114),Z1195,Z1195⟩,⟨Z2257,Z6004,Z2257,Z2257⟩,⟨Z3545,Z7031,Z3545,Z3545⟩⟩,⟨⟨Z489,(R Z4992 u100 100),Z489,Z489⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z5472 u27 27) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6448,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3829,Z7372,Z3829,Z3829⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5120,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1832,(R (R Z5642 u114 114) u127 127),Z1832,Z1832⟩,⟨(R Z2770 u118 118),Z6760,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨(R (R Z4330 u27 27) u91 91),Z7627,(R (R Z4330 u27 27) u91 91),(R (R Z4330 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1015,(R Z5279 u114 114),Z1015,Z1015⟩,⟨Z2166,Z5807,Z2166,Z2166⟩,⟨(R (R Z3233 u61 61) u64 64),Z6890,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4902 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u87 87),(R (R Z5418 u27 27) u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2325,Z6100,Z2325,Z2325⟩,⟨Z3633,Z7147,Z3633,Z3633⟩⟩,⟨⟨(R u28 Z549 28),Z5037,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1692 65),(R (R Z5490 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2616,Z6532,Z2616,Z2616⟩,⟨Z3885,Z7506,Z3885,Z3885⟩⟩,⟨⟨(R u16 (R (R Z783 u8 8) u15 15) 16),Z5148,(R u16 (R (R Z783 u8 8) u15 15) 16),(R u16 (R (R Z783 u8 8) u15 15) 16)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5669 u100 100),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2830,Z6800,Z2830,Z2830⟩,⟨(R Z4420 u127 127),Z7676,(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4804 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u87 87),Z5303,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2207,(R Z5831 u127 127),Z2207,Z2207⟩,⟨Z3373,Z6924,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),Z4929,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5436 u27 27) u91 91),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),Z6228,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3696,Z7202,Z3696,Z3696⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5064,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1743,(R Z5524 u100 100),Z1743,Z1743⟩,⟨Z2656,Z6656,Z2656,Z2656⟩,⟨(R Z4026 u114 114),Z7575,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩,⟨⟨Z879,Z5175,Z879,Z879⟩,⟨Z1952,(R (R (R Z5697 u100 100) u114 114) u127 127),Z1952,Z1952⟩,⟨(R u54 Z2890 54),Z6817,(R u54 Z2890 54),(R u54 Z2890 54)⟩,⟨Z4570,Z7771,Z4570,Z4570⟩⟩⟩,⟨⟨⟨Z178,(R Z4841 u100 100),Z178,Z178⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5323 u27 27) u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2234,(R (R Z5856 u114 114) u127 127),Z2234,Z2234⟩,⟨Z3445,Z6974,Z3445,Z3445⟩⟩,⟨⟨Z467,(R (R Z4958 u27 27) u91 91),Z467,Z467⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5454 u27 27) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6368,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3741,Z7276,Z3741,Z3741⟩⟩,⟨⟨Z647,(R (R Z5091 u27 27) u91 91),Z647,Z647⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5588 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2689,Z6734,Z2689,Z2689⟩,⟨Z4176,Z7607,Z4176,Z4176⟩⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R Z5207 u127 127),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z2044,Z5754,Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6852,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4674 u114 114),Z7801,(R Z4674 u114 114),(R Z4674 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4755,Z7831,(R u65 Z22 65)⟩,⟨(R u28 Z988 28),Z5259,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u121 Z2123 121),Z5792,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6876,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z289,Z4878,Z289,Z289⟩,⟨Z1219,(R Z5397 u114 114),Z1219,Z1219⟩,⟨Z2275,Z6020,Z2275,Z2275⟩,⟨Z3570,Z7059,Z3570,Z3570⟩⟩,⟨⟨Z493,(R (R Z4996 u100 100) u114 114),Z493,Z493⟩,⟨(R u16 Z1614 16),(R (R Z5476 u27 27) u91 91),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2518 57),Z6468,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3839,Z7390,Z3839,Z3839⟩⟩,⟨⟨(R u71 Z745 71),(R Z5127 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R Z5654 u100 100),Z1836,Z1836⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6766,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R (R (R Z4346 u27 27) u91 91) u114 114),Z7637,(R (R (R Z4346 u27 27) u91 91) u114 114),(R (R (R Z4346 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1021 u92 92),Z5285,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2177,(R Z5815 u127 127),Z2177,Z2177⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),Z4910,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R Z5422 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z6136,Z2334,Z2334⟩,⟨Z3647,Z7151,Z3647,Z3647⟩⟩,⟨⟨(R u28 Z556 28),(R Z5043 u114 114),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1700 65),(R (R (R Z5495 u27 27) u91 91) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z6584,Z2632,Z2632⟩,⟨Z3978,Z7539,Z3978,Z3978⟩⟩,⟨⟨(R u65 Z843 65),(R Z5156 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,(R Z5675 u100 100),Z1914,Z1914⟩,⟨(R u23 Z2843 23),Z6804,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨(R (R Z4490 u100 100) u114 114),Z7701,(R (R Z4490 u100 100) u114 114),(R (R Z4490 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4808 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u87 87),(R Z5309 u127 127),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2213,(R Z5838 u114 114),Z2213,Z2213⟩,⟨Z3413,Z6946,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4937 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1405 28),(R (R Z5440 u27 27) u91 91),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2393 126),Z6248,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3712,Z7224,Z3712,Z3712⟩⟩,⟨⟨Z599,Z5069,Z599,Z599⟩,⟨(R (R Z1762 u100 100) u114 114),Z5552,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2661,Z6704,Z2661,Z2661⟩,⟨Z4052,Z7582,Z4052,Z4052⟩⟩,⟨⟨Z888,(R Z5180 u114 114),Z888,Z888⟩,⟨Z1961,(R Z5702 u100 100),Z1961,Z1961⟩,⟨Z2910,Z6824,Z2910,Z2910⟩,⟨(R Z4598 u114 114),Z7777,(R Z4598 u114 114),(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨Z188,(R Z4846 u100 100),Z188,Z188⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5347,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2239,(R Z5867 u127 127),Z2239,Z2239⟩,⟨Z3469,Z7005,Z3469,Z3469⟩⟩,⟨⟨Z476,(R (R Z4962 u27 27) u91 91),Z476,Z476⟩,⟨Z1487,(R (R (R Z5458 u27 27) u91 91) u114 114),Z1487,Z1487⟩,⟨(R (R Z2453 u103 103) u127 127),Z6392,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3759,Z7285,Z3759,Z3759⟩⟩,⟨⟨Z652,(R (R Z5095 u27 27) u91 91),Z652,Z652⟩,⟨Z1820,(R Z5602 u114 114),Z1820,Z1820⟩,⟨(R u124 Z2701 124),Z6742,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z4218,Z7613,Z4218,Z4218⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5213 u27 27) u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5762 u114 114),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4690 u114 114) u127 127),Z7808,(R (R Z4690 u114 114) u127 127),(R (R Z4690 u114 114) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4761,Z7843,(R u65 Z26 65)⟩,⟨Z999,Z5265,Z999,Z999⟩,⟨Z2131,Z5797,Z2131,Z2131⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6881,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z293,Z4884,Z293,Z293⟩,⟨Z1223,(R Z5405 u114 114),Z1223,Z1223⟩,⟨(R u124 Z2284 124),Z6040,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3585,Z7064,Z3585,Z3585⟩⟩,⟨⟨Z526,(R Z5015 u114 114),Z526,Z526⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5481 u27 27) u91 91),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z6484,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3866,Z7493,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z751 71),(R Z5131 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1840,(R Z5658 u100 100),Z1840,Z1840⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6775,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R (R Z4354 u27 27) u91 91),Z7661,(R (R Z4354 u27 27) u91 91),(R (R Z4354 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4788,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1027 23),(R Z5292 u114 114),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R Z2186 u122 122),Z5820,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3335,Z6899,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z370 71),Z4914,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z5426 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2344,Z6184,Z2344,Z2344⟩,⟨Z3656,Z7156,Z3656,Z3656⟩⟩,⟨⟨(R u28 (R u16 Z563 16) 28),Z5048,(R u28 (R u16 Z563 16) 28),(R u28 (R u16 Z563 16) 28)⟩,⟨Z1706,(R (R Z5500 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2643,Z6600,Z2643,Z2643⟩,⟨(R (R Z3992 u27 27) u91 91),Z7548,(R (R Z3992 u27 27) u91 91),(R (R Z3992 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z851 65),Z5161,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,(R (R Z5686 u100 100) u127 127),Z1922,Z1922⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6809,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨(R (R Z4510 u100 100) u127 127),Z7708,(R (R Z4510 u100 100) u127 127),(R (R Z4510 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4816,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1086 54),(R (R (R Z5315 u27 27) u91 91) u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2220,Z5843,Z2220,Z2220⟩,⟨Z3422,Z6956,Z3422,Z3422⟩⟩,⟨⟨Z436,Z4948,Z436,Z436⟩,⟨(R u28 (R Z1415 u27 27) 28),(R (R (R Z5445 u27 27) u91 91) u100 100),(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨Z2402,Z6272,Z2402,Z2402⟩,⟨Z3718,Z7261,Z3718,Z3718⟩⟩,⟨⟨Z618,Z5078,Z618,Z618⟩,⟨Z1773,(R Z5565 u127 127),Z1773,Z1773⟩,⟨Z2667,Z6715,Z2667,Z2667⟩,⟨Z4138,Z7597,Z4138,Z4138⟩⟩,⟨⟨Z904,(R Z5186 u127 127),Z904,Z904⟩,⟨(R Z1971 u118 118),Z5714,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6831,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨Z4630,Z7787,Z4630,Z4630⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4856,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5357 u100 100) u114 114),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2243,Z5964,Z2243,Z2243⟩,⟨Z3475,Z7011,Z3475,Z3475⟩⟩,⟨⟨Z480,Z4971,Z480,Z480⟩,⟨Z1553,(R (R (R Z5463 u27 27) u91 91) u127 127),Z1553,Z1553⟩,⟨(R u16 Z2472 16),Z6408,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3775,Z7307,Z3775,Z3775⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z5099 u27 27) u91 91),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1824,(R Z5626 u114 114),Z1824,Z1824⟩,⟨(R u54 Z2729 54),Z6750,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z4266 u100 100),Z7618,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨Z973,(R (R Z5217 u27 27) u91 91),Z973,Z973⟩,⟨(R (R Z2077 u100 100) u103 103),Z5770,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z6861,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4733,Z7813,Z4733,Z4733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4740,Z7824,(R u1 Z7 1)⟩,⟨Z980,Z5227,Z980,Z980⟩,⟨(R u57 Z2089 57),Z5779,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z6866,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z267,(R Z4867 u127 127),Z267,Z267⟩,⟨Z1182,Z5370,Z1182,Z1182⟩,⟨Z2251,Z5988,Z2251,Z2251⟩,⟨Z3505,Z7020,Z3505,Z3505⟩⟩,⟨⟨Z486,(R Z4985 u114 114),Z486,Z486⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5468 u27 27) u91 91),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R Z2501 u128 128),Z6432,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3795,Z7337,Z3795,Z3795⟩⟩,⟨⟨Z696,Z5116,Z696,Z696⟩,⟨Z1829,Z5635,Z1829,Z1829⟩,⟨(R Z2766 u118 118),Z6756,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R (R (R Z4322 u27 27) u91 91) u100 100),Z7623,(R (R (R Z4322 u27 27) u91 91) u100 100),(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4768,Z7852,(R u65 Z31 65)⟩,⟨Z1008,(R Z5276 u127 127),Z1008,Z1008⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5803 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6887,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4891 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,Z5412,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),Z6068,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3596,Z7124,Z3596,Z3596⟩⟩,⟨⟨(R Z545 u91 91),Z5026,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u1 Z1666 1),(R (R (R Z5487 u27 27) u91 91) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6512,Z2576,Z2576⟩,⟨Z3882,Z7498,Z3882,Z3882⟩⟩,⟨⟨(R u16 Z777 16),Z5141,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5665 u100 100),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2826,Z6795,Z2826,Z2826⟩,⟨Z4392,Z7673,Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4801 u27 27) u91 91) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z5299 u114 114),Z1054,Z1054⟩,⟨Z2196,(R (R Z5827 u114 114) u127 127),Z2196,Z2196⟩,⟨Z3357,Z6912,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),Z4921,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1302 28),(R (R Z5433 u27 27) u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2380 126),Z6212,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3690,Z7167,Z3690,Z3690⟩⟩,⟨⟨Z576,(R (R Z5058 u27 27) u91 91),Z576,Z576⟩,⟨Z1726,Z5513,Z1726,Z1726⟩,⟨Z2649,Z6644,Z2649,Z2649⟩,⟨Z4014,Z7561,Z4014,Z4014⟩⟩,⟨⟨Z864,(R Z5172 u114 114),Z864,Z864⟩,⟨Z1931,(R (R Z5693 u100 100) u114 114),Z1931,Z1931⟩,⟨(R u54 Z2882 54),Z6814,(R u54 Z2882 54),(R u54 Z2882 54)⟩,⟨Z4554,Z7730,Z4554,Z4554⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4838 u100 100),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1114,(R (R Z5320 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2230,(R Z5851 u127 127),Z2230,Z2230⟩,⟨Z3430,Z6967,Z3430,Z3430⟩⟩,⟨⟨Z459,(R (R Z4955 u27 27) u91 91),Z459,Z459⟩,⟨Z1447,(R (R (R Z5450 u27 27) u91 91) u100 100),Z1447,Z1447⟩,⟨Z2431,Z6352,Z2431,Z2431⟩,⟨Z3735,Z7271,Z3735,Z3735⟩⟩,⟨⟨Z635,(R (R Z5088 u27 27) u91 91),Z635,Z635⟩,⟨(R (R Z1791 u3 3) u39 39),Z5581,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2678,Z6725,Z2678,Z2678⟩,⟨(R Z4166 u114 114),Z7603,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩,⟨⟨(R Z914 u114 114),Z5201,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6848,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4654,Z7798,Z4654,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4748,Z7828,(R u65 Z19 65)⟩,⟨(R u28 Z985 28),(R Z5254 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2117 121),(R Z5787 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6872,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4875 u127 127),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨Z1197,Z5387,Z1197,Z1197⟩,⟨Z2260,Z6008,Z2260,Z2260⟩,⟨Z3550,Z7044,Z3550,Z3550⟩⟩,⟨⟨Z490,(R Z4993 u100 100),Z490,Z490⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R Z5473 u27 27) u91 91),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6452,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3830,Z7375,Z3830,Z3830⟩⟩,⟨⟨(R Z703 u94 94),(R Z5121 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1833,(R Z5649 u127 127),Z1833,Z1833⟩,⟨Z2771,Z6761,Z2771,Z2771⟩,⟨(R (R Z4332 u27 27) u91 91),Z7630,(R (R Z4332 u27 27) u91 91),(R (R Z4332 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z35,Z4774,Z35,Z35⟩,⟨(R Z1017 u92 92),Z5281,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2167,(R Z5810 u127 127),Z2167,Z2167⟩,⟨(R (R Z3234 u61 61) u64 64),Z6892,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4905,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u87 87),(R (R (R Z5419 u27 27) u91 91) u100 100),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2326,Z6108,Z2326,Z2326⟩,⟨Z3642,Z7148,Z3642,Z3642⟩⟩,⟨⟨(R u16 Z551 16),Z5038,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1694 65),(R (R Z5491 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z6572,Z2619,Z2619⟩,⟨Z3886,Z7520,Z3886,Z3886⟩⟩,⟨⟨(R u1 Z814 1),Z5149,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R (R Z5671 u100 100) u127 127),Z1902,Z1902⟩,⟨(R u23 Z2834 23),Z6801,(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨(R Z4478 u100 100),Z7677,(R Z4478 u100 100),(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4805 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u87 87),Z5304,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2209,Z5832,Z2209,Z2209⟩,⟨Z3375,Z6925,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R Z4931 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5437 u27 27) u91 91) u114 114),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2388 126),Z6232,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3707,Z7219,Z3707,Z3707⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5066,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1756,(R Z5525 u100 100),Z1756,Z1756⟩,⟨Z2657,Z6664,Z2657,Z2657⟩,⟨Z4030,Z7576,Z4030,Z4030⟩⟩,⟨⟨Z882,(R Z5177 u127 127),Z882,Z882⟩,⟨Z1954,(R Z5698 u100 100),Z1954,Z1954⟩,⟨(R u54 Z2894 54),Z6821,(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨Z4578,Z7772,Z4578,Z4578⟩⟩⟩,⟨⟨⟨Z179,(R Z4842 u100 100),Z179,Z179⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5324 u27 27) u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2236,(R Z5857 u114 114),Z2236,Z2236⟩,⟨Z3446,Z6976,Z3446,Z3446⟩⟩,⟨⟨Z469,(R (R Z4959 u27 27) u91 91),Z469,Z469⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5455 u27 27) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2449 u103 103),Z6372,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3756,Z7277,Z3756,Z3756⟩⟩,⟨⟨Z649,(R (R Z5092 u27 27) u91 91),Z649,Z649⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5589 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2692 u60 60),Z6739,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z4178,Z7608,Z4178,Z4178⟩⟩,⟨⟨Z947,(R (R (R Z5210 u27 27) u91 91) u100 100),Z947,Z947⟩,⟨Z2047,Z5757,Z2047,Z2047⟩,⟨(R u121 Z2954 121),Z6853,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4680 u114 114),Z7802,(R Z4680 u114 114),(R Z4680 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4756 u100 100),Z7832,(R u65 Z23 65)⟩,⟨Z989,(R Z5262 u114 114),Z989,Z989⟩,⟨(R u121 Z2125 121),Z5793,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6877,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z290,Z4880,Z290,Z290⟩,⟨Z1220,Z5399,Z1220,Z1220⟩,⟨(R u124 Z2278 124),Z6024,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3581,Z7060,Z3581,Z3581⟩⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R Z4997 u100 100),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u28 (R u16 Z1623 16) 28),(R (R Z5477 u27 27) u91 91),(R u28 (R u16 Z1623 16) 28),(R u28 (R u16 Z1623 16) 28)⟩,⟨(R u121 Z2544 121),Z6472,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3840,Z7392,Z3840,Z3840⟩⟩,⟨⟨(R u71 Z746 71),(R Z5128 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,(R Z5655 u100 100),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6767,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R (R (R Z4348 u27 27) u91 91) u114 114),Z7654,(R (R (R Z4348 u27 27) u91 91) u114 114),(R (R (R Z4348 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4781,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1022 u92 92),(R Z5286 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2180,(R Z5817 u114 114),Z2180,Z2180⟩,⟨Z3320,Z6896,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z364 71),Z4911,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R (R Z5423 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,Z6168,Z2336,Z2336⟩,⟨Z3649,Z7153,Z3649,Z3649⟩⟩,⟨⟨(R u28 (R u16 Z558 16) 28),(R Z5044 u114 114),(R u28 (R u16 Z558 16) 28),(R u28 (R u16 Z558 16) 28)⟩,⟨(R u65 Z1701 65),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z6588,Z2634,Z2634⟩,⟨Z3982,Z7541,Z3982,Z3982⟩⟩,⟨⟨(R u65 Z845 65),Z5157,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u103 103),(R Z5676 u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2852,Z6805,Z2852,Z2852⟩,⟨(R Z4494 u100 100),Z7702,(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4809 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z5311 u127 127),Z1076,Z1076⟩,⟨Z2214,(R Z5839 u114 114),Z2214,Z2214⟩,⟨Z3415,Z6947,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z428 65),(R Z4940 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1406 28),(R (R (R Z5442 u27 27) u91 91) u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 Z2394 126),Z6252,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3713,Z7225,Z3713,Z3713⟩⟩,⟨⟨Z605,(R Z5072 u127 127),Z605,Z605⟩,⟨(R Z1763 u114 114),Z5556,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2663,Z6708,Z2663,Z2663⟩,⟨Z4058,Z7584,Z4058,Z4058⟩⟩,⟨⟨Z892,(R (R Z5182 u114 114) u127 127),Z892,Z892⟩,⟨Z1963,(R (R Z5704 u100 100) u127 127),Z1963,Z1963⟩,⟨Z2911,Z6825,Z2911,Z2911⟩,⟨Z4602,Z7778,Z4602,Z4602⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4852,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5348,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2240,(R Z5870 u127 127),Z2240,Z2240⟩,⟨Z3470,Z7006,Z3470,Z3470⟩⟩,⟨⟨Z477,(R (R Z4963 u27 27) u91 91),Z477,Z477⟩,⟨(R Z1495 u94 94),(R (R Z5459 u27 27) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z6396,Z2454,Z2454⟩,⟨Z3760,Z7287,Z3760,Z3760⟩⟩,⟨⟨(R u16 Z653 16),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1821,Z5605,Z1821,Z1821⟩,⟨(R u124 Z2710 124),Z6743,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z4234,Z7614,Z4234,Z4234⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5214 u27 27) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2070,Z5765,Z2070,Z2070⟩,⟨(R u121 Z2958 121),Z6858,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4698,Z7809,Z4698,Z4698⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4762 u114 114),Z7844,(R u65 Z27 65)⟩,⟨Z1000,Z5268,Z1000,Z1000⟩,⟨Z2151,Z5798,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6882,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z294,Z4886,Z294,Z294⟩,⟨Z1224,(R (R Z5407 u114 114) u127 127),Z1224,Z1224⟩,⟨(R u124 Z2287 124),Z6048,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3586,Z7087,Z3586,Z3586⟩⟩,⟨⟨(R Z540 u91 91),Z5018,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5482 u27 27) u91 91) u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z6488,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3868,Z7494,Z3868,Z3868⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5132 u100 100) u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1842,(R Z5659 u100 100),Z1842,Z1842⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6776,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R (R Z4358 u27 27) u91 91),Z7665,(R (R Z4358 u27 27) u91 91),(R (R Z4358 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4793 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,Z5294,Z1032,Z1032⟩,⟨(R Z2187 u122 122),(R Z5822 u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨(R Z386 u80 80),(R Z4915 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1280 121),(R (R Z5427 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2345,Z6188,Z2345,Z2345⟩,⟨Z3661,Z7158,Z3661,Z3661⟩⟩,⟨⟨(R u16 Z564 16),Z5051,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1712,(R (R (R Z5502 u27 27) u91 91) u127 127),Z1712,Z1712⟩,⟨Z2644,Z6612,Z2644,Z2644⟩,⟨(R Z4002 u100 100),Z7549,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u65 Z853 65),Z5162,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u103 103),(R (R Z5687 u100 100) u114 114),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6810,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z4518,Z7714,Z4518,Z4518⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R Z5316 u27 27) u91 91),Z1088,Z1088⟩,⟨Z2222,Z5844,Z2222,Z2222⟩,⟨Z3424,Z6963,Z3424,Z3424⟩⟩,⟨⟨Z440,Z4949,Z440,Z440⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R (R Z5446 u27 27) u91 91) u100 100),(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨Z2404,Z6276,Z2404,Z2404⟩,⟨Z3719,Z7265,Z3719,Z3719⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5081,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1779,(R Z5571 u127 127),Z1779,Z1779⟩,⟨Z2669,Z6717,Z2669,Z2669⟩,⟨(R Z4142 u100 100),Z7598,(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩,⟨⟨Z907,Z5187,Z907,Z907⟩,⟨(R Z1973 u118 118),(R Z5724 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6832,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨Z4632,Z7788,Z4632,Z4632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5359 u100 100),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2244,Z5968,Z2244,Z2244⟩,⟨Z3489,Z7012,Z3489,Z3489⟩⟩,⟨⟨Z481,Z4972,Z481,Z481⟩,⟨(R u23 Z1555 23),(R (R Z5464 u27 27) u91 91),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6416,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3780,Z7324,Z3780,Z3780⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5101 u27 27) u91 91) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1825,Z5628,Z1825,Z1825⟩,⟨Z2735,Z6751,Z2735,Z2735⟩,⟨Z4274,Z7619,Z4274,Z4274⟩⟩,⟨⟨(R u28 Z975 28),(R (R Z5218 u27 27) u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5773 u127 127),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2962 121),Z6862,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4734,Z7815,Z4734,Z4734⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4745 u114 114),Z7825,(R u1 Z16 1)⟩,⟨(R u28 Z981 28),Z5238,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2095 57),Z5780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),Z6867,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4868,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u23 Z1187 23),(R Z5376 u114 114),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨Z3517,Z7028,Z3517,Z3517⟩⟩,⟨⟨Z487,Z4986,Z487,Z487⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5469 u27 27) u91 91),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6440,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3799,Z7366,Z3799,Z3799⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5117,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1830,(R Z5638 u114 114),Z1830,Z1830⟩,⟨(R Z2767 u118 118),Z6757,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨(R (R (R Z4324 u27 27) u91 91) u100 100),Z7624,(R (R (R Z4324 u27 27) u91 91) u100 100),(R (R (R Z4324 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4769 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z5277,Z1009,Z1009⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5804 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3231,Z6888,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4893 u114 114) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u87 87),(R Z5414 u127 127),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6080,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,Z7138,Z3613,Z3613⟩⟩,⟨⟨Z546,(R Z5035 u127 127),Z546,Z546⟩,⟨(R u1 Z1672 1),(R (R (R Z5488 u27 27) u91 91) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z6516,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3883,Z7499,Z3883,Z3883⟩⟩,⟨⟨(R u16 (R (R Z779 u8 8) u15 15) 16),(R Z5142 u114 114),(R u16 (R (R Z779 u8 8) u15 15) 16),(R u16 (R (R Z779 u8 8) u15 15) 16)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5667 u100 100),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2827,Z6798,Z2827,Z2827⟩,⟨Z4396,Z7674,Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4802 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R Z5300 u114 114),Z1058,Z1058⟩,⟨Z2198,Z5828,Z2198,Z2198⟩,⟨Z3359,Z6919,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z401 1),Z4927,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5434 u27 27) u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z6216,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3691,Z7171,Z3691,Z3691⟩⟩,⟨⟨Z581,Z5062,Z581,Z581⟩,⟨Z1729,Z5517,Z1729,Z1729⟩,⟨Z2651,Z6648,Z2651,Z2651⟩,⟨Z4018,Z7564,Z4018,Z4018⟩⟩,⟨⟨Z875,Z5173,Z875,Z875⟩,⟨Z1937,(R (R Z5694 u100 100) u114 114),Z1937,Z1937⟩,⟨Z2884,Z6815,Z2884,Z2884⟩,⟨Z4562,Z7732,Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z4839 u100 100),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R Z1123 u94 94),(R (R (R Z5321 u27 27) u91 91) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2232,(R Z5853 u114 114),Z2232,Z2232⟩,⟨Z3441,Z6968,Z3441,Z3441⟩⟩,⟨⟨Z461,(R (R Z4956 u27 27) u91 91),Z461,Z461⟩,⟨Z1461,(R (R (R Z5451 u27 27) u91 91) u100 100),Z1461,Z1461⟩,⟨Z2434,Z6356,Z2434,Z2434⟩,⟨Z3737,Z7273,Z3737,Z3737⟩⟩,⟨⟨Z641,(R (R Z5089 u27 27) u91 91),Z641,Z641⟩,⟨Z1805,(R Z5583 u127 127),Z1805,Z1805⟩,⟨Z2682,Z6726,Z2682,Z2682⟩,⟨Z4170,Z7605,Z4170,Z4170⟩⟩,⟨⟨(R Z915 u114 114),(R Z5202 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2041,Z5747,Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z6849,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4662,Z7799,Z4662,Z4662⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4752,Z7829,(R u65 Z20 65)⟩,⟨Z986,(R Z5255 u100 100),Z986,Z986⟩,⟨(R u121 Z2119 121),(R Z5790 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z6874,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z287,Z4876,Z287,Z287⟩,⟨Z1200,(R Z5389 u127 127),Z1200,Z1200⟩,⟨(R u124 Z2271 124),Z6012,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3563,Z7048,Z3563,Z3563⟩⟩,⟨⟨Z491,(R Z4994 u100 100),Z491,Z491⟩,⟨Z1606,(R (R Z5474 u27 27) u91 91),Z1606,Z1606⟩,⟨Z2507,Z6460,Z2507,Z2507⟩,⟨Z3835,Z7378,Z3835,Z3835⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5122,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1834,(R Z5651 u127 127),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6762,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨(R (R Z4334 u27 27) u91 91),Z7631,(R (R Z4334 u27 27) u91 91),(R (R Z4334 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1018 u92 92),Z5282,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2173,Z5811,Z2173,Z2173⟩,⟨Z3317,Z6893,Z3317,Z3317⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z4906 u27 27) u91 91),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1233 u87 87),(R (R Z5420 u27 27) u91 91),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2330,Z6120,Z2330,Z2330⟩,⟨Z3644,Z7149,Z3644,Z3644⟩⟩,⟨⟨(R u28 (R u16 Z552 16) 28),Z5039,(R u28 (R u16 Z552 16) 28),(R u28 (R u16 Z552 16) 28)⟩,⟨(R u65 Z1695 65),(R (R (R Z5493 u27 27) u91 91) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z6576,Z2620,Z2620⟩,⟨Z3974,Z7532,Z3974,Z3974⟩⟩,⟨⟨(R u1 Z817 1),(R Z5151 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,(R Z5672 u100 100),Z1903,Z1903⟩,⟨Z2836,Z6802,Z2836,Z2836⟩,⟨(R Z4482 u100 100),Z7697,(R Z4482 u100 100),(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4806 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1073 u87 87),(R Z5306 u127 127),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2210,(R Z5834 u127 127),Z2210,Z2210⟩,⟨Z3376,Z6927,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),Z4932,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5438 u27 27) u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z6240,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3708,Z7220,Z3708,Z3708⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5067 u114 114),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5531 u100 100) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2658,Z6672,Z2658,Z2658⟩,⟨Z4038,Z7580,Z4038,Z4038⟩⟩,⟨⟨Z885,(R Z5178 u114 114),Z885,Z885⟩,⟨Z1957,(R Z5699 u100 100),Z1957,Z1957⟩,⟨Z2897,Z6822,Z2897,Z2897⟩,⟨Z4590,Z7773,Z4590,Z4590⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4843 u100 100) u114 114),Z181,Z181⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5326 u27 27) u91 91) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2237,(R (R Z5859 u114 114) u127 127),Z2237,Z2237⟩,⟨Z3449,Z6977,Z3449,Z3449⟩⟩,⟨⟨Z470,(R (R (R Z4960 u27 27) u91 91) u114 114),Z470,Z470⟩,⟨Z1484,(R (R Z5456 u27 27) u91 91),Z1484,Z1484⟩,⟨(R (R Z2451 u103 103) u127 127),Z6376,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3757,Z7278,Z3757,Z3757⟩⟩,⟨⟨Z650,(R (R Z5093 u27 27) u91 91),Z650,Z650⟩,⟨(R Z1817 u103 103),(R (R Z5592 u100 100) u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2697 124),Z6740,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨(R Z4206 u100 100),Z7609,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5211 u27 27) u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5760 u127 127),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u121 Z2955 121),Z6854,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4682 u114 114),Z7803,(R Z4682 u114 114),(R Z4682 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4758,Z7835,(R u65 Z24 65)⟩,⟨(R u28 Z990 28),Z5263,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u121 Z2126 121),(R Z5795 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6878,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z291,(R Z4882 u127 127),Z291,Z291⟩,⟨Z1221,(R Z5403 u114 114),Z1221,Z1221⟩,⟨(R u124 Z2280 124),Z6028,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3582,Z7061,Z3582,Z3582⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4998 u100 100),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5478 u27 27) u91 91),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u121 Z2547 121),Z6476,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,Z7489,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z748 71),(R Z5129 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,(R Z5656 u100 100),Z1838,Z1838⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6771,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R (R Z4350 u27 27) u91 91),Z7656,(R (R Z4350 u27 27) u91 91),(R (R Z4350 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4784 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5288,Z1023,Z1023⟩,⟨(R Z2183 u122 122),Z5818,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3321,Z6897,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),Z4912,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R (R Z5424 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,Z6172,Z2339,Z2339⟩,⟨Z3651,Z7154,Z3651,Z3651⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z5046 u114 114) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5498 u27 27) u91 91) u114 114) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z6592,Z2637,Z2637⟩,⟨Z3986,Z7542,Z3986,Z3986⟩⟩,⟨⟨(R u65 Z847 65),Z5158,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u103 103),(R (R Z5679 u100 100) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6806,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨(R Z4500 u100 100),Z7704,(R Z4500 u100 100),(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4810 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R Z5313 u27 27) u91 91),Z1079,Z1079⟩,⟨Z2217,(R Z5840 u114 114),Z2217,Z2217⟩,⟨Z3417,Z6951,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z430 65),(R Z4946 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1408 28),(R (R (R Z5443 u27 27) u91 91) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2396,Z6260,Z2396,Z2396⟩,⟨Z3715,Z7232,Z3715,Z3715⟩⟩,⟨⟨Z606,(R (R Z5073 u27 27) u91 91),Z606,Z606⟩,⟨(R (R Z1764 u100 100) u114 114),Z5559,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2665,Z6713,Z2665,Z2665⟩,⟨Z4082,Z7585,Z4082,Z4082⟩⟩,⟨⟨Z895,Z5183,Z895,Z895⟩,⟨Z1965,(R (R Z5706 u100 100) u127 127),Z1965,Z1965⟩,⟨Z2914,Z6827,Z2914,Z2914⟩,⟨Z4610,Z7779,Z4610,Z4610⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4853 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5352 u100 100),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨Z3471,Z7009,Z3471,Z3471⟩⟩,⟨⟨Z478,(R (R (R Z4965 u27 27) u91 91) u127 127),Z478,Z478⟩,⟨(R Z1496 u94 94),(R (R Z5460 u27 27) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u16 Z2461 16),Z6400,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3762,Z7288,Z3762,Z3762⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z5097 u27 27) u91 91),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1822,Z5613,Z1822,Z1822⟩,⟨(R (R Z2715 u100 100) u114 114),Z6744,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4240,Z7615,Z4240,Z4240⟩⟩,⟨⟨Z970,(R (R Z5215 u27 27) u91 91),Z970,Z970⟩,⟨Z2071,(R Z5767 u127 127),Z2071,Z2071⟩,⟨(R u121 Z2959 121),Z6859,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4712,Z7810,Z4712,Z4712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4763,Z7846,(R u65 Z28 65)⟩,⟨Z1002,(R Z5271 u114 114),Z1002,Z1002⟩,⟨(R (R Z2157 u46 46) u58 58),Z5799,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6883,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z295,(R Z4888 u127 127),Z295,Z295⟩,⟨Z1225,Z5408,Z1225,Z1225⟩,⟨(R Z2290 u100 100),Z6052,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3589,Z7091,Z3589,Z3589⟩⟩,⟨⟨Z541,(R Z5020 u127 127),Z541,Z541⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5483 u27 27) u91 91),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2556 u114 114),Z6492,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3875,Z7495,Z3875,Z3875⟩⟩,⟨⟨(R u16 Z770 16),(R Z5135 u100 100),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1844,(R Z5660 u100 100),Z1844,Z1844⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6777,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R (R Z4360 u27 27) u91 91),Z7667,(R (R Z4360 u27 27) u91 91),(R (R Z4360 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4796,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1034 23),Z5295,(R u23 Z1034 23),(R u23 Z1034 23)⟩,⟨(R Z2188 u122 122),(R Z5823 u114 114),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3352,Z6903,Z3352,Z3352⟩⟩,⟨⟨Z387,Z4917,Z387,Z387⟩,⟨Z1288,(R (R Z5428 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2346,Z6192,Z2346,Z2346⟩,⟨Z3663,Z7164,Z3663,Z3663⟩⟩,⟨⟨(R u28 (R u16 Z565 16) 28),(R Z5053 u127 127),(R u28 (R u16 Z565 16) 28),(R u28 (R u16 Z565 16) 28)⟩,⟨Z1720,(R (R Z5503 u27 27) u91 91),Z1720,Z1720⟩,⟨Z2645,Z6620,Z2645,Z2645⟩,⟨(R Z4004 u100 100),Z7550,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5164 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R Z5688 u100 100),Z1924,Z1924⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6811,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨(R Z4530 u114 114),Z7723,(R Z4530 u114 114),(R Z4530 u114 114)⟩⟩⟩,⟨⟨⟨Z141,(R Z4825 u127 127),Z141,Z141⟩,⟨Z1103,(R (R Z5317 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2223,(R Z5846 u127 127),Z2223,Z2223⟩,⟨Z3425,Z6964,Z3425,Z3425⟩⟩,⟨⟨Z452,(R (R Z4952 u27 27) u91 91),Z452,Z452⟩,⟨(R (R u28 (R Z1418 u27 27) 28) u60 60),(R (R (R Z5447 u27 27) u91 91) u100 100),(R (R u28 (R Z1418 u27 27) 28) u60 60),(R (R u28 (R Z1418 u27 27) 28) u60 60)⟩,⟨Z2407,Z6280,Z2407,Z2407⟩,⟨Z3721,Z7266,Z3721,Z3721⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5082 u114 114),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5577,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2670,Z6718,Z2670,Z2670⟩,⟨Z4150,Z7599,Z4150,Z4150⟩⟩,⟨⟨Z911,(R Z5191 u127 127),Z911,Z911⟩,⟨(R Z1974 u118 118),(R Z5738 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6835,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨Z4636,Z7789,Z4636,Z4636⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5363,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2246,Z5976,Z2246,Z2246⟩,⟨Z3493,Z7014,Z3493,Z3493⟩⟩,⟨⟨Z482,(R Z4978 u127 127),Z482,Z482⟩,⟨Z1557,(R (R Z5465 u27 27) u91 91),Z1557,Z1557⟩,⟨Z2481,Z6420,Z2481,Z2481⟩,⟨Z3782,Z7325,Z3782,Z3782⟩⟩,⟨⟨Z683,Z5108,Z683,Z683⟩,⟨Z1826,(R Z5631 u127 127),Z1826,Z1826⟩,⟨Z2758,Z6752,Z2758,Z2758⟩,⟨Z4278,Z7620,Z4278,Z4278⟩⟩,⟨⟨Z976,(R (R Z5219 u27 27) u91 91),Z976,Z976⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5775 u114 114),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z6863,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4735,Z7817,Z4735,Z4735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29965 ok29965)
