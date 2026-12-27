import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s32862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026940568519524363) (lf 90117) (lf 90117)) (node (lf 12953460909) (lf 7822320307239519846454) (lf 12953460909) (lf 12953460909)) (node (lf 12544200349672429731860) (lf 1130491476795719692) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007229) (lf 6051198665889813790732) (lf 2007229) (lf 2007229))) (node (node (lf 385035) (lf 123159530078232) (lf 385035) (lf 385035)) (node (lf 9224218816401005428890) (lf 123157785264186) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 1130512368456482842) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 7231862348601457147924) (lf 3277089) (lf 3277089))) (node (node (lf 14698111123) (lf 125357211287616) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 8634031099575349706824) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1130512369932877872) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 828759099197227040) (lf 3244363) (lf 3244363))) (node (node (lf 10847144912193109417990) (lf 7379562415175108132908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147973) (lf 1144050653250650198) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007267) (lf 675614716265152520) (lf 2007267) (lf 2007267)) (node (lf 3359103) (lf 972885284000301124) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597603) (lf 1835032) (lf 1597603) (lf 1597603)) (node (lf 20669939732) (lf 981884780365398070) (lf 20669939732) (lf 20669939732)) (node (lf 52232775720983) (lf 1103469879568367636) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 828747003226963980) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 126458870415384) (lf 1812127763) (lf 1812127763)) (node (lf 11732696719070832541742) (lf 9371972912422530613306) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15101321435) (lf 1130514567882424352) (lf 15101321435) (lf 15101321435)) (node (lf 3440941) (lf 1044936278552674324) (lf 3440941) (lf 3440941))) (node (node (lf 1319063) (lf 15034122324) (lf 1319063) (lf 1319063)) (node (lf 13490495621) (lf 1035951073020133448) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755017) (lf 134704671424600) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 8191327234213792120864) (lf 3359067) (lf 3359067))) (node (node (lf 129204227498147) (lf 8633977040986658373676) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979607107) (lf 1144040764222718054) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 7969714090555602108424) (lf 2007253) (lf 2007253)) (node (lf 11543085067) (lf 8560181067388035842110) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 10000375941) (lf 100061329932312) (lf 10000375941) (lf 10000375941)) (node (lf 105015642841255) (lf 9371972910223507357750) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 1130488178931875862) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 828755799320117260) (lf 3178765) (lf 3178765))) (node (node (lf 5704425477) (lf 126455380754476) (lf 5704425477) (lf 5704425477)) (node (lf 175926222913568) (lf 954868679890862144) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 1130512369127571492) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 828752501456273430) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 136354072559706) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1117009263874195540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992207901063921706) (lf 134703462613062) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3424615) (lf 8191246171619522560036) (lf 3424615) (lf 3424615))) (node (node (lf 59926403915789) (lf 1026943871886327852) (lf 59926403915789) (lf 59926403915789)) (node (lf 14765555852) (lf 1130485978969063432) (lf 14765555852) (lf 14765555852)) (node (lf 17114783927) (lf 882806691161735176) (lf 17114783927) (lf 17114783927)) (node (lf 94563771711499) (lf 8191327255104513048646) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 9740205143287027277830) (lf 981890277923356696) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16644571321) (lf 7822320309438543102010) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189211) (lf 1103500666028621846) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326231) (lf 828747003763834900) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 1035951072483262528) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 137999850012710) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 7305631313796454940698) (lf 3522881) (lf 3522881))) (node (node (lf 6778298403) (lf 6863008545114027376684) (lf 6778298403) (lf 6778298403)) (node (lf 57729796874311) (lf 9372062998708729348180) (lf 57729796874311) (lf 57729796874311)) (node (lf 17047568614) (lf 5460866824533992112136) (lf 17047568614) (lf 17047568614)) (node (lf 3375481) (lf 891803991053746214) (lf 3375481) (lf 3375481))) (node (node (lf 792728653582860428) (lf 8043618185729653817398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 1103490769484300296) (lf 6107586627) (lf 6107586627)) (node (lf 2056315) (lf 8560172030501967134728) (lf 2056315) (lf 2056315)) (lf 1053944574500093963)))) (node (node (node (node (lf 155659) (lf 128657893703691) (lf 155659) (lf 155659)) (node (lf 483379) (lf 8412616117599299239990) (lf 483379) (lf 483379)) (node (lf 119311307530437) (lf 134702523580428) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884832141406) (lf 828743704692031500) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1140957193) (lf 1117009263874179096) (lf 1140957193) (lf 1140957193)) (node (lf 12953559213) (lf 1116994970223034426) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 1130525562596212762) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 8191093040436098662420) (lf 3211559) (lf 3211559))) (node (node (lf 2214813717) (lf 139650862661696) (lf 2214813717) (lf 2214813717)) (node (lf 55531042021381) (lf 123158724788296) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577798375) (lf 138000521101360) (lf 16577798375) (lf 16577798375)) (node (lf 3342673) (lf 972878685319921696) (lf 3342673) (lf 3342673))) (node (node (lf 15436406946) (lf 1008911881190506540) (lf 15436406946) (lf 15436406946)) (node (lf 128106595147913) (lf 1117015867520909402) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023651) (lf 828747002958528520) (lf 2023651) (lf 2023651)) (node (lf 3506559) (lf 972886383511928902) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409359877) (lf 16643981336) (lf 1409359877) (lf 1409359877)) (node (lf 34638307680279) (lf 1053942375477067830) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 1130494775867523092) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 7453178237092054122508) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 1035953265466703896) (lf 14161191059) (lf 14161191059)) (node (lf 12953575607) (lf 9150639005135377612858) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212121) (lf 1130525562998865952) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178801) (lf 891794095449096212) (lf 3178801) (lf 3178801))) (node (node (lf 1564827) (lf 136353669906516) (lf 1564827) (lf 1564827)) (node (lf 15369674949) (lf 8634103157169387765832) (lf 15369674949) (lf 15369674949)) (node (lf 136904835916005) (lf 1130511271360757822) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 828759099465662500) (lf 3277151) (lf 3277151))) (node (node (lf 128654404575394) (lf 8043735273822407524396) (lf 128654404575394) (lf 128654404575394)) (node (lf 15772246211) (lf 9371981942711529554020) (lf 15772246211) (lf 15772246211)) (node (lf 8121147479) (lf 7231862342004387381256) (lf 8121147479) (lf 8121147479)) (node (lf 12885426187) (lf 7969885260326791331908) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 13221666949) (lf 1053942375476805656) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 9371999931821271629878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601361141784) (lf 1130496975025029142) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326221) (lf 101164465651724) (lf 3326221) (lf 3326221))) (node (node (lf 116558232961156) (lf 102266795671606) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389105) (lf 9150539929242110165056) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1130525563267301412) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 882806692101259286) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 15705309290) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 9150566961834990714964) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772442827) (lf 1130525565549002822) (lf 15772442827) (lf 15772442827)) (node (lf 3391851) (lf 1044925280483409956) (lf 3391851) (lf 3391851))) (node (node (lf 11068532859376786243596) (lf 8486529189186280128556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264484952) (lf 972878683709308936) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 837769590141796363) (lf 1044953867785797712) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 13422895236) (lf 1116998268757737496) (lf 13422895236) (lf 13422895236)) (node (lf 11585104751532957909018) (lf 8412616119798322495546) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 1130531059885998102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 693635711844433940) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 119859250413626) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 8486529200181396406336) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 1130500274902138922) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195205) (lf 891813891624452122) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565667) (lf 8043600165833586163756) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 1144034160575987798) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 7305541231908302716936) (lf 974947) (lf 974947)) (node (lf 3473785) (lf 7969786166841337839658) (lf 3473785) (lf 3473785))) (node (node (lf 3288719403) (lf 8633913996089433210934) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 137997836746760) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 8191246156226359771144) (lf 1007675) (lf 1007675)) (lf 123158187737099)))) (node (node (node (node (lf 548883) (lf 11543085080) (lf 548883) (lf 548883)) (node (lf 12550856883) (lf 9371846809433940754486) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237781) (lf 134699570298892) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783967) (lf 7453151215494289850380) (lf 17114783967) (lf 17114783967))) (node (node (lf 2214731785) (lf 125351037157400) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956091) (lf 8634058113476532584506) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843421) (lf 1130494776672829472) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 828759098391920660) (lf 3326247) (lf 3326247))) (node (node (lf 2214764557) (lf 15034024008) (lf 2214764557) (lf 2214764557)) (node (lf 13490495683) (lf 1117002666804428872) (lf 13490495683) (lf 13490495683)) (node (lf 15504007335) (lf 1130531061630828592) (lf 15504007335) (lf 15504007335)) (node (lf 3424597) (lf 8191237162221244547104) (lf 3424597) (lf 3424597))) (node (node (lf 1400875) (lf 9150449846254446313516) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 9150639022727563657306) (lf 128107668906121) (lf 128107668906121)) (node (lf 2056403) (lf 8559982879317617229832) (lf 2056403) (lf 2056403)) (node (lf 109955994812427) (lf 118759604551760) (lf 109955994812427) (lf 109955994812427)))) (node (node (node (lf 4630618117) (lf 94563771711512) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 9371927874227233570870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1103486372243030036) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 828750301761896460) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 140200551866551) (lf 900825484362317888) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709958095064) (lf 1130496975964553252) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309873) (lf 999880487445594132) (lf 3309873) (lf 3309873))) (node (node (lf 1827007) (lf 15301640278) (lf 1827007) (lf 1827007)) (node (lf 8412670170696942895236) (lf 9150620998433449492552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 1103500668712976446) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375461) (lf 891813892295540772) (lf 3375461) (lf 3375461))) (node (node (lf 1417261) (lf 8634031084182186917932) (lf 1417261) (lf 1417261)) (node (lf 14832722117) (lf 9150639029324633423974) (lf 14832722117) (lf 14832722117)) (node (lf 8523800631) (lf 8191093033839028895752) (lf 8523800631) (lf 8523800631)) (node (lf 1835019) (lf 972885277557784644) (lf 1835019) (lf 1835019)))) (node (node (node (lf 319495) (lf 954865381221548056) (lf 319495) (lf 319495)) (node (lf 9076653869361651826838) (lf 864793388808405050) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 138001058545686) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 1044912086343876620) (lf 3260687) (lf 3260687))) (node (node (lf 47832447000599) (lf 12214517814) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115557171361) (lf 1026926274868330560) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772442787) (lf 134702523793446) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 999900282413105174) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 128658162139236) (lf 15235063971) (lf 15235063971)) (node (lf 15436677319) (lf 1053965472334954580) (lf 15436677319) (lf 15436677319)) (node (lf 1126029114627145898) (lf 1130525565817438282) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3285391) (lf 855785095410728998) (lf 3285391) (lf 3285391))) (node (node (lf 103915460059301) (lf 8634112148975479734316) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513254010252492816) (lf 1103478674856214536) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775456473) (lf 855758701360300040) (lf 136905775456473) (lf 136905775456473)) (lf 123157516566539))) (node (node (node (lf 221195) (lf 123158724673560) (lf 221195) (lf 221195)) (node (lf 103916399648939) (lf 9371846811632964010042) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 1130494776270176282) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326235) (lf 6272613642368306118676) (lf 3326235) (lf 3326235))) (node (node (lf 48929945329673) (lf 128655343566906) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 9371981922920320254016) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1130512369530224682) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 891797393983979546) (lf 3162439) (lf 3162439))) (node (node (lf 125355399856260) (lf 8633895976193365557292) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745221) (lf 136354475212886) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007699) (lf 828743704423596040) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 882809992917844030) (lf 3219847) (lf 3219847))) (node (node (lf 4228243499) (lf 7822284278442500816950) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 1130525561388253192) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056379) (lf 972852292208951304) (lf 2056379) (lf 2056379)) (lf 123159530078219)))) (node (node (node (node (lf 1335429) (lf 13422362648) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 8412670160794827784246) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 1103464382010146836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 8559955859918876213260) (lf 3162371) (lf 3162371))) (node (node (lf 5436088337) (lf 123159932780568) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705591) (lf 1035951072080609338) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 138001058627616) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 891813891221798932) (lf 3309867) (lf 3309867))) (node (node (lf 1279072873855795212) (lf 136352864600136) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 15369543875) (lf 8486484168583169130568) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 138001998348358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359063) (lf 8560181050895361425440) (lf 3359063) (lf 3359063))) (node (node (lf 90067113590792198824411146) (lf 8043681230626878980140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874296258696) (lf 1117018066946818148) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1728691) (lf 7010483398720960593928) (lf 1728691) (lf 1728691)) (node (lf 125351036649483) (lf 1044953873154637912) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 9463472261) (lf 1116987273641295896) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091751) (lf 1144037462869262390) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 1103500665894404116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 6272631652368769122316) (lf 3227913) (lf 3227913))) (node (node (lf 204821) (lf 11543429164) (lf 204821) (lf 204821)) (node (lf 1581121) (lf 8486403099391829803072) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 138001058660388) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 828750302432985110) (lf 3424565) (lf 3424565))) (node (node (lf 4362346513) (lf 17046683734) (lf 4362346513) (lf 4362346513)) (node (lf 47834058006599) (lf 981901273039814740) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016073) (lf 134703328395332) (lf 16712016073) (lf 16712016073)) (node (lf 3506533) (lf 882795692287361060) (lf 3506533) (lf 3506533))) (node (node (lf 59926403964965) (lf 1026915279752052780) (lf 59926403964965) (lf 59926403964965)) (node (lf 14765605060) (lf 1130480481410842632) (lf 14765605060) (lf 14765605060)) (node (lf 17114800375) (lf 8560036922513145774088) (lf 17114800375) (lf 17114800375)) (node (lf 16643981323) (lf 8560289157077627813956) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 40133852274697) (lf 1144016568389681176) (lf 40133852274697) (lf 40133852274697)) (node (lf 136352328261814) (lf 8486367067296275890234) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006204616) (lf 1103492969447112726) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211543) (lf 7969669061156398088212) (lf 3211543) (lf 3211543))) (node (node (lf 10256777044238889312262) (lf 126456051843126) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 869299194305118368) (lf 8412697187890150195264) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930162520101) (lf 1103490771497566246) (lf 59930162520101) (lf 59930162520101)) (node (lf 3350935) (lf 1044917583902015510) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 139653412798566) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 8634103163766457532500) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925351) (lf 138003608223824) (lf 1925351) (lf 1925351)) (node (lf 3424627) (lf 101166210482214) (lf 3424627) (lf 3424627))) (node (node (lf 97318390243469) (lf 7084387493895012302902) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1103486371437723656) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933528) (lf 7453367386077380771848) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 981886979388424203))) (node (node (node (lf 9887652990688889487364) (lf 1117002666804314136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816351084699) (lf 8634031091878768312378) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 138001058578458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 720657309608706068) (lf 3490077) (lf 3490077))) (node (node (lf 10330573015638421438472) (lf 116561118134336) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235342531) (lf 8043735289215570313288) (lf 15235342531) (lf 15235342531)) (node (lf 9003056068993060733092) (lf 1130531061228175402) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293511) (lf 828752502127362080) (lf 3293511) (lf 3293511))) (node (node (lf 56628540203047) (lf 7379535393577343860780) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 1117018059967332438) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 8559955857719852957704) (lf 679987) (lf 679987)) (node (lf 3441021) (lf 972881985465417790) (lf 3441021) (lf 3441021))) (node (node (lf 1369129474381430828) (lf 8412580088802280210486) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 51133264076821) (lf 1130485979237498892) (lf 51133264076821) (lf 51133264076821)) (node (lf 208915397443676) (lf 8560289124092278980616) (lf 208915397443676) (lf 208915397443676)) (lf 15033090059))))) (node (node (node (node (node (lf 155653) (lf 1053962166686400523) (lf 155653) (lf 155653)) (node (lf 12886352044) (lf 900819986804178998) (lf 12886352044) (lf 12886352044)) (node (lf 12544182333624451366932) (lf 1130494775330652172) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1810621) (lf 6124985642184786214924) (lf 1810621) (lf 1810621))) (node (node (lf 647179) (lf 1026937269984591896) (lf 647179) (lf 647179)) (node (lf 9224227823600260169882) (lf 1026922976333447226) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869909) (lf 1130514567479771162) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 7305649324896429572116) (lf 3227941) (lf 3227941))) (node (node (lf 14698373275) (lf 126456722931776) (lf 14698373275) (lf 14698373275)) (node (lf 46734143692867) (lf 9150539933640156676168) (lf 46734143692867) (lf 46734143692867)) (node (lf 56631493189671) (lf 1103492971191943216) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 882806692772347936) (lf 3178833) (lf 3178833))) (node (node (lf 88859811120685952352403462) (lf 7822284272944942678060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1026943874973335642) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251)) (node (lf 3383707) (lf 1044942878038360132) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106663500726404) (lf 15301640216) (lf 106663500726404) (lf 106663500726404)) (node (lf 169328146415636) (lf 123157516828726) (lf 169328146415636) (lf 169328146415636)) (node (lf 48934106488855) (lf 1130491477332590612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 7010456379322219577356) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 128657893703704) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405495) (lf 8634112156672061128762) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114603743) (lf 134700912476192) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 7969849205141493235732) (lf 3457325) (lf 3457325))) (node (node (lf 1564833) (lf 125358553464916) (lf 1564833) (lf 1564833)) (node (lf 125908377215173) (lf 1053965471529648200) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738633) (lf 138003206307928) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 828753601907441700) (lf 3391835) (lf 3391835))) (node (node (lf 129205167038635) (lf 9150485875051465343020) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175256455500754599946) (lf 1117021365481701482) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 8191075019440519381000) (lf 2023543) (lf 2023543)) (node (lf 12214255627) (lf 972881979022901310) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 11074117765) (lf 981884780365135896) (lf 11074117765) (lf 11074117765)) (node (lf 100617327796375) (lf 9150620988537844842550) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 1103469879702585366) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149))) (node (node (lf 10000416900) (lf 128654404042796) (lf 10000416900) (lf 10000416900)) (node (lf 106115691421881) (lf 8043735284817523802176) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 134701180911652) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7969732112650693017622) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1144030862041071700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355992207901063725098) (lf 138001997496390) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3457383) (lf 8560181053094384680996) (lf 3457383) (lf 3457383))) (node (node (lf 11068262641749675245580) (lf 1053965469650599980) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 1130488177992351752) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 891813890416492552) (lf 16577781943) (lf 16577781943)) (node (lf 981879282806915083) (lf 8560262136579375169606) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 1122436) (lf 123158187737112) (lf 1122436) (lf 1122436)) (node (lf 1531963) (lf 900822185827434554) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1130522263792844822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 7010456383720266088468) (lf 3408153) (lf 3408153))) (node (node (lf 13745439023113) (lf 109963645616186) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 1053965470992777280) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 1103503965637296166) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 7969714100451206758426) (lf 3547567) (lf 3547567))) (node (node (lf 6778363941) (lf 7379517379178834346028) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453641) (lf 123159932780630) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908913) (lf 5682227753418909384712) (lf 1908913) (lf 1908913)) (node (lf 3408249) (lf 8560181054193896308774) (lf 3408249) (lf 3408249))) (node (node (lf 846773498580123788) (lf 1008908583326662710) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107586579) (lf 1130512367248523272) (lf 6107586579) (lf 6107586579)) (node (lf 1040507) (lf 7453376393276635529224) (lf 1040507) (lf 1040507)) (lf 1144016568389681163)))) (node (node (node (node (lf 286731) (lf 139653010145291) (lf 286731) (lf 286731)) (node (lf 417827) (lf 8486403093894271664182) (lf 417827) (lf 417827)) (node (lf 119311307530389) (lf 138001058463756) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884832141374) (lf 7010429357724455305228) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214731789) (lf 1144030862041055256) (lf 2214731789) (lf 2214731789)) (node (lf 105565801365676) (lf 1144016568389910586) (lf 105565801365676) (lf 105565801365676)) (node (lf 14832853205) (lf 1130531060154433562) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 8560027921910960783380) (lf 3227943) (lf 3227943))) (node (node (lf 2214813709) (lf 116561655005256) (lf 2214813709) (lf 2214813709)) (node (lf 11953868501719538221060) (lf 1026930672914841672) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257863) (lf 1103500667773452336) (lf 15638257863) (lf 15638257863)) (node (lf 3277139) (lf 999900283084193824) (lf 3277139) (lf 3277139))) (node (node (lf 126456052375714) (lf 8412580083304722071596) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107668906181) (lf 1144037465285181530) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023635) (lf 7231817306008113594376) (lf 2023635) (lf 2023635)) (node (lf 3539327) (lf 999907981276201030) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483101701) (lf 17046683672) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 1116992771199778870) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1103478675661520916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 693631313797922828) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 1144039658134208536) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117047) (lf 9371999934020294885434) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025212065) (lf 1130531060557086752) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211569) (lf 7969885233938512265236) (lf 3211569) (lf 3211569))) (node (node (lf 1826971) (lf 139652204838996) (lf 1826971) (lf 1826971)) (node (lf 14295801989) (lf 9150611991234194735176) (lf 14295801989) (lf 14295801989)) (node (lf 128108608659657) (lf 1130512370872401982) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 792723699739787300) (lf 3318163) (lf 3318163))) (node (node (lf 128655344107691) (lf 1008922876306948140) (lf 128655344107691) (lf 128655344107691)) (node (lf 15772377291) (lf 9150639028225121796196) (lf 15772377291) (lf 15772377291)) (node (lf 8121147447) (lf 7305649318299359805448) (lf 8121147447) (lf 8121147447)) (node (lf 14227767307) (lf 8560181070686570725444) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 13221798021) (lf 1116992771199516696) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925158) (lf 9372062982216054931510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 1103478675795738646) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 972878683977744396) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 105565330604086) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389089) (lf 9371900858127027437632) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772475619) (lf 1130531060825522212) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 891813891356016662) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 16644833400) (lf 11208532131) (lf 11208532131)) (node (lf 13423403202) (lf 9371927890719907987540) (lf 13423403202) (lf 13423403202)) (node (lf 15772442795) (lf 1130531063107223622) (lf 15772442795) (lf 15772442795)) (node (lf 3441003) (lf 8191327236412815376420) (lf 3441003) (lf 3441003))) (node (node (lf 97318390292645) (lf 8634103141776224976940) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 999900281473581064) (lf 206716307161192) (lf 206716307161192)) (node (lf 864791188308672523) (lf 1044957166320730192) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 1638537) (lf 954873077803057176) (lf 1638537) (lf 1638537)) (node (lf 11585104749883086422042) (lf 8486403096093294919738) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 1130491477735243802) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244315) (lf 7969687075554907602964) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346057) (lf 15033909306) (lf 48929945346057) (lf 48929945346057)) (node (lf 97322144410151951708749891) (lf 8634103152771341254720) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134568224772871192612) (lf 134702523826218) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3227973) (lf 101165405175834) (lf 3227973) (lf 3227973))) (node (node (lf 125905692565637) (lf 1008906383632285740) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 125359358771286) (lf 48933703852101) (lf 48933703852101)) (node (lf 974931) (lf 5534689829625983565832) (lf 974931) (lf 974931)) (node (lf 3506553) (lf 972878685991010346) (lf 3506553) (lf 3506553))) (node (node (lf 3288719399) (lf 9150422830154240180278) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1103500665089097736) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 8560181037701221892104) (lf 2089211) (lf 2089211)) (lf 1144019866924613643)))) (node (node (node (node (lf 548899) (lf 12214255640) (lf 548899) (lf 548899)) (node (lf 12282388643) (lf 954863182332723254) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 137998105182220) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783935) (lf 666609716033650700) (lf 17114783935) (lf 17114783935))) (node (node (lf 3288473609) (lf 128649974693912) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 9150566947541339553850) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 1130496975696117792) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 7969786154746709934100) (lf 3162411) (lf 3162411))) (node (node (lf 6241394709) (lf 125357748158536) (lf 6241394709) (lf 6241394709)) (node (lf 117111478853827) (lf 1144024264971305032) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577781959) (lf 134702926594110) (lf 16577781959) (lf 16577781959)) (node (lf 3473749) (lf 8560172043696106668064) (lf 3473749) (lf 3473749))) (node (node (lf 58827831877675) (lf 9371810775139363586092) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044953874296258756) (lf 9371999951612480929882) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2056371) (lf 6125039683181291503624) (lf 2056371) (lf 2056371)) (node (lf 116553869885451) (lf 122058139484240) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 2483200005) (lf 981879282806915096) (lf 2483200005) (lf 2483200005)) (node (lf 11437512780695877238806) (lf 1026943872557416502) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 1130507970007253012) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 7010483400919983849484) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 8043681241621995257920) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764448) (lf 1103478676735262756) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326257) (lf 1044916484390387732) (lf 3326257) (lf 3326257))) (node (node (lf 999903581619568790) (lf 15435874390) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1630279) (lf 9371981927318366765128) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 1130525565012131902) (lf 16712016101) (lf 16712016101)) (node (lf 3391845) (lf 101166076264484) (lf 3391845) (lf 3391845))) (node (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 13624713357) (lf 9371999958209550696550) (lf 13624713357) (lf 13624713357)) (node (lf 7986798679) (lf 828753600028393480) (lf 7986798679) (lf 7986798679)) (node (lf 15301640203) (lf 999906875724660804) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 581639) (lf 102260353220632) (lf 581639) (lf 581639)) (node (lf 9076653868811560468630) (lf 8043645209526441345082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454554312) (lf 1103486372377247766) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293455) (lf 5903633724897170210836) (lf 3293455) (lf 3293455))) (node (node (lf 47832446984211) (lf 119858981978166) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115557105825) (lf 1035933474257289280) (lf 106115557105825) (lf 106115557105825)) (node (lf 8634112179769926238370) (lf 138001058676774) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 882787995705966614) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 136354743648356) (lf 11476983971) (lf 11476983971)) (node (lf 15436669122) (lf 1117015867118256212) (lf 15436669122) (lf 15436669122)) (node (lf 7315742821) (lf 1130531063375659082) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023))) (node (node (lf 95119232770189) (lf 9150638997438796218412) (lf 95119232770189) (lf 95119232770189)) (node (lf 184723389923344) (lf 1130500272620437512) (lf 184723389923344) (lf 184723389923344)) (node (lf 136905775456441) (lf 7969849198544423469064) (lf 136905775456441) (lf 136905775456441)) (lf 1026920777309929483))) (node (node (node (lf 352267) (lf 1026930672914726936) (lf 352267) (lf 352267)) (node (lf 103916399583387) (lf 954865381355978810) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 1130496975293464602) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 828750302298767380) (lf 3375389) (lf 3375389))) (node (node (lf 48930482233353) (lf 136351925076026) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 9371999937318829768768) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 1130514568553513002) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 8560181047596826542106) (lf 3211591) (lf 3211591))) (node (node (lf 1026915284114751620) (lf 9150404810258172526636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 139653010145366) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007667) (lf 7305577260705321746440) (lf 1007667) (lf 1007667)) (node (lf 3375485) (lf 891817192172601406) (lf 3375485) (lf 3375485))) (node (node (lf 4228243495) (lf 864791189785149494) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1130531058946473992) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 999873890375827464) (lf 1007725) (lf 1007725)) (lf 1026937269984591883)))) (node (node (node (node (lf 1597573) (lf 14227767320) (lf 1597573) (lf 1597573)) (node (lf 837769598262853778) (lf 8486457137089800208438) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 675621316220600340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 6051225687487578062860) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 1026940568519524376) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705583) (lf 1053965470590124090) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418639) (lf 1130507970812559392) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326251) (lf 101165002522644) (lf 3326251) (lf 3326251))) (node (node (lf 1279072873453092876) (lf 139651399532616) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125908377182403) (lf 9150566955237920948296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 134703731900490) (lf 1908841) (lf 1908841)) (node (lf 3408215) (lf 972865486348484640) (lf 3408215) (lf 3408215))) (node (node (lf 90068884478223274941366282) (lf 1008916279237083180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874296242312) (lf 1144039664711090276) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224480056518695862450) (lf 7231844327605877866504) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 128649974185995) (lf 1044957171689521246) (lf 128649974185995) (lf 128649974185995)))) (node (node (node (lf 10000343173) (lf 1144008871808172056) (lf 10000343173) (lf 10000343173)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 972858891627593748) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 7453223273088327909388) (lf 3260681) (lf 3260681))) (node (node (lf 5704458261) (lf 119858310889516) (lf 5704458261) (lf 5704458261)) (node (lf 35738356162593) (lf 8633977051981774651456) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1130507971080994852) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 720658409120333846) (lf 3473717) (lf 3473717))) (node (node (lf 1297071879269580816) (lf 15034171482) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 56630687899719) (lf 123159530094676) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 138001863278660) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 8191237164420267802660) (lf 3539301) (lf 3539301))) (node (node (lf 26941055082509) (lf 1116987273641639980) (lf 26941055082509) (lf 26941055082509)) (node (lf 13557596300) (lf 1103463281693196296) (lf 13557596300) (lf 13557596300)) (node (lf 16712130791) (lf 6494019600652427411464) (lf 16712130791) (lf 16712130791)) (node (lf 17046683659) (lf 972886377069412422) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 9739988966106397196292) (lf 900825483422728216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136352328261814) (lf 8633941019886220738618) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007624) (lf 1130514567211335702) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227927) (lf 8559964871516177481748) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044238822162438) (lf 128655075131446) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 869299194305052832) (lf 9150566950839874437184) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 55531981545509) (lf 1130512369261789222) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375425) (lf 6125039693076896153626) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 136355146301546) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 9150611997831264501844) (lf 57729259987013) (lf 57729259987013)) (node (lf 2089195) (lf 138004279394384) (lf 2089195) (lf 2089195)) (node (lf 3506547) (lf 972878685722574886) (lf 3506547) (lf 3506547))) (node (node (lf 103915728511117) (lf 7379535399074901999670) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 1130507969201946632) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521933496) (lf 882780299124572168) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 123157785034759))) (node (node (node (lf 11610988677) (lf 1144024264971190296) (lf 11610988677) (lf 11610988677)) (node (lf 9224227824150620029098) (lf 9150539925943575281722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 1130507970409906202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 7969714097152671875092) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 12885606464) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1008922878185996360) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 134702523875376) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 7969732118148251156512) (lf 3342663) (lf 3342663))) (node (node (lf 10846928735012479320070) (lf 8043618180232095678508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 1117019159478976598) (lf 57729796874249) (lf 57729796874249)) (node (lf 13651140118577370775602) (lf 5903633718300100444168) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3473789) (lf 1044939579503476798) (lf 3473789) (lf 3473789))) (node (node (lf 1369121227842879504) (lf 8486367065097252634678) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972254741) (lf 1103466580496564236) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 5534689831825006821388) (lf 2056413) (lf 2056413)) (lf 125351037157387))))) (node (node (node (node (node (lf 286725) (lf 1144034160575987723) (lf 286725) (lf 286725)) (node (lf 1466419) (lf 8043681236124437119030) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 1130496974353940492) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 137455329837244) (lf 6272559594774731063308) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 647215) (lf 1035944469373550616) (lf 647215) (lf 647215)) (node (lf 12953559227) (lf 1035930175722405946) (lf 12953559227) (lf 12953559227)) (node (lf 761947) (lf 134700509823002) (lf 761947) (lf 761947)) (node (lf 3309861) (lf 738671708118220820) (lf 3309861) (lf 3309861))) (node (node (lf 120409073868947) (lf 128655746220096) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530236715075) (lf 9371900862525073948744) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400238713586335814) (lf 1130514568956166192) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3211601) (lf 891813892027105312) (lf 3211601) (lf 3211601))) (node (node (lf 127005875298467) (lf 864785692227010604) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906183) (lf 1035951074228093018) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007219) (lf 8559964864919107715080) (lf 2007219) (lf 2007219)) (node (lf 3408255) (lf 909835988728627270) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1089541) (lf 15435874328) (lf 1089541) (lf 1089541)) (node (lf 20669825044) (lf 1026920777310191670) (lf 20669825044) (lf 20669825044)) (node (lf 47834326425623) (lf 738671711003901972) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 7231817308207136849932) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 136354475212824) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 9150620990736868098106) (lf 12953575611) (lf 12953575611)) (node (lf 17114587355) (lf 137999447359520) (lf 17114587355) (lf 17114587355)) (node (lf 3506477) (lf 882786896194338836) (lf 3506477) (lf 3506477))) (node (node (lf 1826977) (lf 126458065109076) (lf 1826977) (lf 1826977)) (node (lf 117111478853765) (lf 1117015866312949832) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059760200) (lf 134705074077790) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490139) (lf 7453250307880231714852) (lf 3490139) (lf 3490139))) (node (node (lf 129205167022243) (lf 9371846803936382615596) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175328513094792527882) (lf 1144042963245973610) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523817079) (lf 8560009900915381501960) (lf 8523817079) (lf 8523817079)) (node (lf 12482723847) (lf 1044939574134571070) (lf 12482723847) (lf 12482723847)))) (node (node (node (lf 13221601413) (lf 123157516566552) (lf 13221601413) (lf 13221601413)) (node (lf 105015642742935) (lf 9371981917422762115126) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 1130491477466808342) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 828759097855049740) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 136350985551916) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421873) (lf 1008922877649125440) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 137999715794980) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 828753600967917590) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 15302656100) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1008926177526235220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 1103500669249847366) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309929) (lf 972867685371740196) (lf 3309929) (lf 3309929))) (node (node (lf 11068532859376786292772) (lf 1117015864433901612) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 1103469878763061256) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 909828288926007304) (lf 2039929) (lf 2039929)) (node (lf 123156845395979) (lf 8560289158177139441734) (lf 123156845395979) (lf 123156845395979)))) (node (node (node (lf 13422895236) (lf 1026926274868150296) (lf 13422895236) (lf 13422895236)) (node (lf 34638576050203) (lf 8043681238323460374586) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 1103503964563554326) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 7305604288900155785236) (lf 3490073) (lf 3490073))) (node (node (lf 48929945346069) (lf 116560715481146) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033730115) (lf 1117015865776078912) (lf 5033730115) (lf 5033730115)) (node (lf 13134568226422340206660) (lf 1130525563401519142) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359043) (lf 7453223280784909303834) (lf 3359043) (lf 3359043))) (node (node (lf 6778298373) (lf 7822239236948668891180) (lf 6778298373) (lf 6778298373)) (node (lf 57730333745223) (lf 1026940568519524438) (lf 57730333745223) (lf 57730333745223)) (node (lf 1900720) (lf 5903588682303826657288) (lf 1900720) (lf 1900720)) (node (lf 3424633) (lf 1044926379995037734) (lf 3424633) (lf 3424633))) (node (node (lf 846771849111306380) (lf 8412553067204515938358) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102157552558725185994768402) (lf 1130514566271811592) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007723) (lf 891787498379329544) (lf 1007723) (lf 1007723)) (lf 954868679756480523)))) (node (node (node (node (lf 548875) (lf 1053967664244621323) (lf 548875) (lf 548875)) (node (lf 417811) (lf 8633977046484216512566) (lf 417811) (lf 417811)) (node (lf 117112149942421) (lf 1130507969470382092) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902398014) (lf 7231790286609372577804) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288473613) (lf 119852807929880) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 1008926175781404730) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 1103472079396962336) (lf 1810651) (lf 1810651)) (node (lf 3260711) (lf 828753600833699860) (lf 3260711) (lf 3260711))) (node (node (lf 6241394715) (lf 13422477384) (lf 6241394715) (lf 6241394715)) (node (lf 11953940559313576148996) (lf 1035937872303800392) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 1103503966308384816) (lf 15638257831) (lf 15638257831)) (node (lf 3375445) (lf 7305793446681575456800) (lf 3375445) (lf 3375445))) (node (node (lf 15436529831) (lf 8486367059599694495788) (lf 15436529831) (lf 15436529831)) (node (lf 119310502109321) (lf 9150612001129799385178) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023603) (lf 7305604282303086018568) (lf 2023603) (lf 2023603)) (node (lf 196619) (lf 1044943977549987910) (lf 196619) (lf 196619)))) (node (node (node (lf 4630585349) (lf 900814488306286616) (lf 4630585349) (lf 4630585349)) (node (lf 65425170161687) (lf 1144014369366655030) (lf 65425170161687) (lf 65425170161687)) (node (lf 103367511432038939215151126) (lf 134702523645972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 7969687071156861091852) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 1144042956669141016) (lf 12013723795) (lf 12013723795)) (node (lf 17114341567) (lf 9372062984415078187066) (lf 17114341567) (lf 17114341567)) (node (lf 123710025179297) (lf 1130494776941264932) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 8560181044298291658772) (lf 3244337) (lf 3244337))) (node (node (lf 1564823) (lf 14630469718) (lf 1564823) (lf 1564823)) (node (lf 15369543813) (lf 9371972920119112007752) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 1130514569895690302) (lf 16712016103) (lf 16712016103)) (node (lf 3342687) (lf 7969786163542802956324) (lf 3342687) (lf 3342687))) (node (node (lf 1053944578930204834) (lf 8412670155297269645356) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129207314768067) (lf 9371999957110039068772) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800679) (lf 738665111048454152) (lf 8523800679) (lf 8523800679)) (node (lf 704523) (lf 909834882237677636) (lf 704523) (lf 704523)))) (node (node (node (lf 73735) (lf 864793387331960856) (lf 73735) (lf 73735)) (node (lf 9076653869361651925142) (lf 7379562422871689527354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 1130500273559961622) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 891789697402585100) (lf 3211535) (lf 3211535))) (node (node (lf 14228299908) (lf 109963377180726) (lf 14228299908) (lf 14228299908)) (node (lf 106115691323553) (lf 981890277923536960) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 101165136740374) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 17047486590) (lf 11476967587) (lf 11476967587)) (node (lf 126457260597442) (lf 1026943874570682452) (lf 126457260597442) (lf 126457260597442)) (node (lf 15772246187) (lf 138002265931850) (lf 15772246187) (lf 15772246187)) (node (lf 3457387) (lf 828755801064947750) (lf 3457387) (lf 3457387))) (node (node (lf 103915728511147) (lf 9150611975841031946284) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1130494775062216712) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 1044936277747367944) (lf 206716307161176) (lf 206716307161176)) (node (lf 954863182198259723) (lf 8560289168072744091736) (lf 954863182198259723) (lf 954863182198259723)))) (node (node (node (lf 13422895236) (lf 109956934729752) (lf 13422895236) (lf 13422895236)) (node (lf 105016045559987) (lf 8633977048683239768122) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825607806998102042) (lf 1130493676758532122) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277083) (lf 6051252713483388846100) (lf 3277083) (lf 3277083))) (node (node (lf 18143619751945) (lf 125356808634426) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277955) (lf 9371972915721065496640) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 138001058709546) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260741) (lf 882790194729222170) (lf 3260741) (lf 3260741))) (node (node (lf 94569074278532) (lf 8412535047308448284716) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 126458870415446) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 5682263782215928414216) (lf 974899) (lf 974899)) (node (lf 3539321) (lf 8560181056392919564330) (lf 3539321) (lf 3539321))) (node (node (lf 4228259887) (lf 9371783759039157452854) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1130522262853320712) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 909801896888844296) (lf 2056427) (lf 2056427)) (lf 116554004594699)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388627) (lf 8043735279319965663286) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 1103503963892465676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114587327) (lf 7969660049559096819724) (lf 17114587327) (lf 17114587327))) (node (node (lf 5435957257) (lf 136347495612440) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956079) (lf 9371927876426256826426) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 1130500274231050272) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 855785094202769428) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888104259596) (lf 126457259802696) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 125907571876035) (lf 1008926176720928840) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577781927) (lf 138001461477438) (lf 16577781927) (lf 16577781927)) (node (lf 3490133) (lf 891800692518862880) (lf 3490133) (lf 3490133))) (node (node (lf 58827831894059) (lf 7822320301741961707564) (lf 58827831894059) (lf 58827831894059)) (node (lf 972888033719779464) (lf 1035953273654001764) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859795) (lf 6272613635771236352008) (lf 1859795) (lf 1859795)) (node (lf 119852807421963) (lf 127555697705040) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 4630683653) (lf 123156845395992) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 1035951071812173878) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 1130512368053829652) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 7305631306099873546252) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 1008916280579260480) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095008) (lf 1130500274499485732) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375413) (lf 8191327227616722354196) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 15704342614) (lf 1318945) (lf 1318945)) (node (lf 47833655337027) (lf 9150639012831959007304) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638241481) (lf 1130531062570352702) (lf 15638241481) (lf 15638241481)) (node (lf 3424613) (lf 972878685588357156) (lf 3424613) (lf 3424613))) (node (node (lf 26941055131661) (lf 9371900847131911159852) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832722061) (lf 9372063008604333998182) (lf 14832722061) (lf 14832722061)) (node (lf 7986798647) (lf 7305658325498614562824) (lf 7986798647) (lf 7986798647)) (node (lf 15435874315) (lf 1044942872669454404) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1122313) (lf 123157785034776) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 1008911882130030650) (lf 136902151184567) (lf 136902151184567)) (node (lf 123159866671304) (lf 1130507970141470742) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326223) (lf 828744804740546580) (lf 3326223) (lf 3326223))) (node (node (lf 10256632912558071889926) (lf 15033876534) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288670369) (lf 1116998268757917760) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 1130507971215212582) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 891795194960723990) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 139653278580836) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1144037464882528340) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 134704670638160) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 891813892429758502) (lf 3359091) (lf 3359091))) (node (node (lf 103915460059277) (lf 9371999926323713490988) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513254010252492816) (lf 134702523547656) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775325369) (lf 8560145008904202862600) (lf 136905775325369) (lf 136905775325369)) (lf 864793387331960843))) (node (node (node (lf 614411) (lf 1035937872303685656) (lf 614411) (lf 614411)) (node (lf 105015911276715) (lf 8043735281518988918842) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 1130500273828397082) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 7010483405318030360596) (lf 3391773) (lf 3391773))) (node (node (lf 10330573015638421454868) (lf 139650460008506) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13624729795) (lf 9372062987713613070400) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004484) (lf 138000118448170) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3227975) (lf 1044919782925271066) (lf 3227975) (lf 3227975))) (node (node (lf 125355869642884) (lf 9371765739143089799212) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259970569) (lf 1035953265466703958) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 666607517010395144) (lf 811091) (lf 811091)) (node (lf 3391869) (lf 909831590682116158) (lf 3391869) (lf 3391869))) (node (node (lf 1450033) (lf 8043645207327418089526) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 1103463281961631756) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007709) (lf 1044909887320621064) (lf 1007709) (lf 1007709)) (lf 1053958868151468043)))) (node (node (node (node (lf 1335443) (lf 704536) (lf 1335443) (lf 1335443)) (node (lf 3422855189) (lf 9150539923744552026166) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834291348) (lf 1130485979774369812) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 1053962166686400536) (lf 1204243) (lf 1204243)) (node (lf 11732417495893935570990) (lf 1144037463137697850) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1576329145188302926) (lf 891800695404544032) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3375405) (lf 972878684514615316) (lf 3375405) (lf 3375405))) (node (node (lf 1279072873855746060) (lf 14227783764) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 14295834821) (lf 9371927884122838220872) (lf 14295834821) (lf 14295834821)) (node (lf 66527500755045) (lf 16443179088) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490135) (lf 999887084515360800) (lf 3490135) (lf 3490135))) (node (node (lf 90068884532267569981440010) (lf 8412616112101741101100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1053968771675144294) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 7305631303900850290696) (lf 2040053) (lf 2040053)) (node (lf 139646432641035) (lf 891817185193279550) (lf 139646432641035) (lf 139646432641035)))) (node (node (node (lf 11074084997) (lf 900819985864507416) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669479) (lf 8634103147273783115830) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 1130522263658627092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 7969732107153134878732) (lf 3293449) (lf 3293449))) (node (node (lf 5704458261) (lf 15033794604) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 9150485886046581620800) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 1103489671851704356) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 7969714098252183502870) (lf 3506485) (lf 3506485))) (node (node (lf 15101075617) (lf 125358956118106) (lf 15101075617) (lf 15101075617)) (node (lf 56630687948871) (lf 1026937269984608340) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 1130525565414785092) (lf 1925227) (lf 1925227)) (node (lf 3359079) (lf 891802891542118436) (lf 3359079) (lf 3359079))) (node (node (lf 59926672416805) (lf 1008926174841880620) (lf 59926672416805) (lf 59926672416805)) (node (lf 14765605004) (lf 1130484879457419272) (lf 14765605004) (lf 14765605004)) (node (lf 16712130743) (lf 828759097586614280) (lf 16712130743) (lf 16712130743)) (node (lf 900814488306286599) (lf 999907975236288582) (lf 900814488306286599) (lf 900814488306286599)))) (node (node (node (lf 79791760533807327459983364) (lf 954868679756480536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16644513974) (lf 9150449853951027707962) (lf 16644513974) (lf 16644513974)) (node (lf 1117015867454554312) (lf 134700241387542) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277079) (lf 6125012668180596998164) (lf 3277079) (lf 3277079))) (node (node (lf 12282159251) (lf 136351656640566) (lf 12282159251) (lf 12282159251)) (node (lf 869299194036617376) (lf 9371927879724791709760) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 59930430971973) (lf 1130514568285077542) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 828750302701420570) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 139653681234026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 9371972926716181774420) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089191) (lf 1103503968992739416) (lf 2089191) (lf 2089191)) (node (lf 3539315) (lf 999900283486847014) (lf 3539315) (lf 3539315))) (node (node (lf 103915460010125) (lf 7822257256844736544822) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1103489669972656136) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 7969876220142187741192) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 123157785034763))) (node (node (node (lf 11543879812) (lf 116554004594712) (lf 11543879812) (lf 11543879812)) (node (lf 9224227824150620029082) (lf 9371900854828492554298) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 1103489671180615706) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 8560009907512451268628) (lf 3178785) (lf 3178785))) (node (node (lf 6107389979) (lf 119859653066816) (lf 6107389979) (lf 6107389979)) (node (lf 15235375299) (lf 8412670170690432434248) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867796758692) (lf 1130507971886301232) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162443) (lf 828753601639006240) (lf 3162443) (lf 3162443))) (node (node (lf 10847144907794593103878) (lf 1008908582655574060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 1144040757645852758) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023669) (lf 828744803935240200) (lf 2023669) (lf 2023669)) (node (lf 3506557) (lf 891820490707484740) (lf 3506557) (lf 3506557))) (node (node (lf 11215908654132681342992) (lf 8633941017687197483062) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51132995510293) (lf 1130488178260787212) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056381) (lf 5682263784414951669772) (lf 2056381) (lf 2056381)) (lf 139646433148939))))) (node (node (node (node (node (lf 548869) (lf 125359358771211) (lf 548869) (lf 548869)) (node (lf 450611) (lf 1008916279908171830) (lf 450611) (lf 450611)) (node (lf 12544200349672429617172) (lf 1130500272888872972) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2089087) (lf 6493920523659648335884) (lf 2089087) (lf 2089087))) (node (node (lf 9961593105863934033926) (lf 1053958868151468056) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12685107373) (lf 1053944574500323386) (lf 12685107373) (lf 12685107373)) (node (lf 761941) (lf 137999044706330) (lf 761941) (lf 761941)) (node (lf 3162407) (lf 7969732111551181389844) (lf 3162407) (lf 3162407))) (node (node (lf 119859250946194) (lf 136352327729216) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042054213) (lf 981894675970048072) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 134701986218032) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3244369) (lf 101165807829024) (lf 3244369) (lf 3244369))) (node (node (lf 12215181474) (lf 8043645201829859950636) (lf 12215181474) (lf 12215181474)) (node (lf 119310502125705) (lf 1053965472737607770) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056439) (lf 5903651732698609958920) (lf 2056439) (lf 2056439)) (node (lf 3441023) (lf 108863999836230) (lf 3441023) (lf 3441023)))) (node (node (node (lf 872488965) (lf 15704342552) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 1035927976699150390) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1103473178103300116) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 139653010145304) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117051) (lf 9371981919621785370682) (lf 140200686117051) (lf 140200686117051)) (node (lf 139653010940122) (lf 1103500666699710496) (lf 139653010940122) (lf 139653010940122)) (node (lf 3522861) (lf 7969876226739257507860) (lf 3522861) (lf 3522861))) (node (node (lf 1269911) (lf 128657088397396) (lf 1269911) (lf 1269911)) (node (lf 125907571875973) (lf 1144037464077221960) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257893) (lf 138003608961118) (lf 15638257893) (lf 15638257893)) (node (lf 3539291) (lf 7969759141945038684196) (lf 3539291) (lf 3539291))) (node (node (lf 102266125508770) (lf 954857684774584364) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698504387) (lf 1144050659827368056) (lf 14698504387) (lf 14698504387)) (node (lf 8121147495) (lf 828752500516749320) (lf 8121147495) (lf 8121147495)) (node (lf 12482723851) (lf 891820483728162884) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 11074183301) (lf 1026920777309929496) (lf 11074183301) (lf 11074183301)) (node (lf 135802505322647) (lf 9150639002936354357302) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691760790363645214744) (lf 1130494776001740822) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293453) (lf 7969786150348663422988) (lf 3293453) (lf 3293453))) (node (node (lf 14228299922) (lf 139649520484396) (lf 14228299922) (lf 14228299922)) (node (lf 106115691421857) (lf 8486457142587358347328) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 1103503965503078436) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 828759098526138390) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 15436873830) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8412697198885266473044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992207350703931434) (lf 1103503967784779846) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3359083) (lf 999889283538616356) (lf 3359083) (lf 3359083))) (node (node (lf 11068532857727317475340) (lf 1144037462198173740) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 1130491476527284232) (lf 6376005711) (lf 6376005711)) (node (lf 66528440295513) (lf 101164197216264) (lf 66528440295513) (lf 66528440295513)) (node (lf 1053936877918584843) (lf 1044946171204337738) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 13422895236) (lf 1053947873035026456) (lf 13422895236) (lf 13422895236)) (node (lf 11585104751532957909034) (lf 1008916280176607290) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 1130525562327777302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 7453178241490100633620) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 12482953274) (lf 18143619768329) (lf 18143619768329)) (node (lf 5570601027) (lf 1144037463540351040) (lf 5570601027) (lf 5570601027)) (node (lf 13134568226422340206628) (lf 1130531060959739942) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178821) (lf 828753601236353050) (lf 3178821) (lf 3178821))) (node (node (lf 10773348923200854310916) (lf 819749695953223724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 1117012562409111638) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007735) (lf 828739306377019400) (lf 1007735) (lf 1007735)) (node (lf 3449251) (lf 8560262118987189125158) (lf 3449251) (lf 3449251))) (node (node (lf 846773498580074636) (lf 8486340043499488362550) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698586323) (lf 134699301863432) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 7969885227341442498568) (lf 1007707) (lf 1007707)) (lf 105558888153099)))) (node (node (node (node (lf 286739) (lf 1144039658134208523) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 9150485880549023481910) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 1130512367516958732) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884831944766) (lf 7305577262904345001996) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 5435957261) (lf 15033090072) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244535) (lf 8412697184591615311930) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1130493677161185312) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 7453250299084138692628) (lf 3309863) (lf 3309863))) (node (node (lf 1812111373) (lf 119860189937736) (lf 1812111373) (lf 1812111373)) (node (lf 11953940565910847266820) (lf 1053952271081717832) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15504007367) (lf 1130525564072607792) (lf 15504007367) (lf 15504007367)) (node (lf 3391829) (lf 882793493264105504) (lf 3391829) (lf 3391829))) (node (node (lf 126456052375714) (lf 8633941012189639344172) (lf 126456052375714) (lf 126456052375714)) (node (lf 128106595131529) (lf 9371972930014716657754) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056419) (lf 693629114774667272) (lf 2056419) (lf 2056419)) (node (lf 94560952975371) (lf 111063023091786) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 2483134469) (lf 954857684640038936) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578662) (lf 1008926175512969270) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038389123694614) (lf 138001058529300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 6125039685380314759180) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 7822320312737077985344) (lf 12819325111) (lf 12819325111)) (node (lf 123709890961569) (lf 1103475378200330276) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260721) (lf 972858889278717972) (lf 3260721) (lf 3260721))) (node (node (lf 1826967) (lf 1835094) (lf 1826967) (lf 1826967)) (node (lf 125908377182341) (lf 8634112164368642523208) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257865) (lf 138001460625470) (lf 15638257865) (lf 15638257865)) (node (lf 3514795) (lf 855785095276511268) (lf 3514795) (lf 3514795))) (node (node (lf 128655344099490) (lf 8486457131592242069548) (lf 128655344099490) (lf 128655344099490)) (node (lf 128657491845314) (lf 9372063007504822370404) (lf 128657491845314) (lf 128657491845314)) (node (lf 8523800663) (lf 7969732104954111623176) (lf 8523800663) (lf 8523800663)) (node (lf 14630469643) (lf 8560199085085080240196) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 188423) (lf 900822184887795736) (lf 188423) (lf 188423)) (node (lf 9076626847213796245654) (lf 7822284280641524072506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026697) (lf 134702523662358) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 8560181039900245147660) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (node (lf 106115557171377) (lf 123158187917376) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 1130500274633703462) (lf 15772442819) (lf 15772442819)) (node (lf 3506491) (lf 972878684648833046) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 126459138850916) (lf 12013838499) (lf 12013838499)) (node (lf 126457260597442) (lf 1035951073825439828) (lf 126457260597442) (lf 126457260597442)) (node (lf 129207851638955) (lf 1103500669518282826) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539307) (lf 828759099599880230) (lf 3539307) (lf 3539307))) (node (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252492816) (lf 1130496974085505032) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 206716307046488) (lf 7305766411889671651336) (lf 206716307046488) (lf 206716307046488)) (lf 981884780365135883))) (node (node (node (lf 106507) (lf 981894675969933336) (lf 106507) (lf 106507)) (node (lf 105016045559963) (lf 9150485882748046737466) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 1103473178505953306) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293467) (lf 6125039689778361270292) (lf 3293467) (lf 3293467))) (node (node (lf 48930482233365) (lf 126456320278586) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624713411) (lf 8634112159970596012096) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 1130507971483648042) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342661) (lf 8560172040397571784730) (lf 3342661) (lf 3342661))) (node (node (lf 125355869642914) (lf 8486322023603420708908) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 128657893703766) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007715) (lf 5903624711100845686792) (lf 1007715) (lf 1007715)) (node (lf 3187075) (lf 101166881570864) (lf 3187075) (lf 3187075))) (node (node (lf 3154468903) (lf 7379562420672666271798) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1103503963624030216) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 8560199052099731406856) (lf 2056411) (lf 2056411)) (lf 981901273039798283)))) (node (node (node (node (lf 1204357) (lf 12885426200) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 1008922876978036790) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 1130525561656688652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443547838) (lf 8191020978444014092300) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3288604689) (lf 139646433148952) (lf 3288604689) (lf 3288604689)) (node (lf 34638576148527) (lf 1026943872825851962) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 134702523744288) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 882806691967041556) (lf 3244331) (lf 3244331))) (node (node (lf 1279072873855795220) (lf 128656283091016) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 14295802051) (lf 8412697192288196706376) (lf 14295802051) (lf 14295802051)) (node (lf 15503777959) (lf 134703463465030) (lf 15503777959) (lf 15503777959)) (node (lf 3539285) (lf 7969885240535582031904) (lf 3539285) (lf 3539285))) (node (node (lf 58827831861283) (lf 900814489246040108) (lf 58827831861283) (lf 58827831861283)) (node (lf 1044945627757707400) (lf 1053967672163516516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1859763) (lf 828750301493461000) (lf 1859763) (lf 1859763)) (node (lf 15032582155) (lf 999917876880851032) (lf 15032582155) (lf 15032582155)))) (node (node (node (lf 4630814725) (lf 1053936877918584856) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957911) (lf 1053965470321688630) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 134700107169812) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211529) (lf 7969714092754625363980) (lf 3211529) (lf 3211529))) (node (node (lf 172051) (lf 116559775957036) (lf 172051) (lf 172051)) (node (lf 1144019871287689398) (lf 8412616123096857378880) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123709823844512) (lf 134702523777060) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391797) (lf 8560262109091584475156) (lf 3391797) (lf 3391797))) (node (node (lf 4362346521) (lf 16643981398) (lf 4362346521) (lf 4362346521)) (node (lf 56629748359235) (lf 9372062992111659581512) (lf 56629748359235) (lf 56629748359235)) (node (lf 136904835899593) (lf 1130514570298343492) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457381) (lf 7305793448880598712356) (lf 3457381) (lf 3457381))) (node (node (lf 24741897609229) (lf 123156845740076) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832672909) (lf 9372063010803357253738) (lf 14832672909) (lf 14832672909)) (node (lf 7986667575) (lf 747672310303211528) (lf 7986667575) (lf 7986667575)) (node (lf 15704342539) (lf 8560262135479863541828) (lf 15704342539) (lf 15704342539)))) (node (node (node (lf 40133852209157) (lf 1026922976333217816) (lf 40133852209157) (lf 40133852209157)) (node (lf 12886417590) (lf 8412580091001303466042) (lf 12886417590) (lf 12886417590)) (node (lf 136354476007636) (lf 1130512368188047382) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 675621313334919188) (lf 3162391) (lf 3162391))) (node (node (lf 10256777027746147745798) (lf 125356540198966) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 869299194305118384) (lf 1144019866924793920) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139264549) (lf 1130511269750145062) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309887) (lf 8560181045397803286550) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 136354877866086) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 8486529211176512684116) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 134705073340496) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 909828290939273254) (lf 3391859) (lf 3391859))) (node (node (lf 103915728511141) (lf 9372062976718496792620) (lf 103915728511141) (lf 103915728511141)) (node (lf 184723389874192) (lf 138001058430984) (lf 184723389874192) (lf 184723389874192)) (node (lf 136904835801273) (lf 7305793433487435923464) (lf 136904835801273) (lf 136904835801273)) (lf 954865381221548043))) (node (node (node (lf 1155085) (lf 1053952271081603096) (lf 1155085) (lf 1155085)) (node (lf 105015911211163) (lf 1008922877246472250) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 134702523695130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 7305631310497920057364) (lf 3440925) (lf 3440925))) (node (node (lf 10330573015638421454856) (lf 109964048269376) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14161600707) (lf 954873077937373256) (lf 14161600707) (lf 14161600707)) (node (lf 1099005867797004452) (lf 1130525563669954602) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260743) (lf 8191327230915257237530) (lf 3260743) (lf 3260743))) (node (node (lf 1368103) (lf 7084387488397454164012) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1053967664244621398) (lf 57730333810761) (lf 57730333810761)) (node (lf 811059) (lf 7969660047360073564168) (lf 811059) (lf 811059)) (node (lf 3416479) (lf 104465953325118) (lf 3416479) (lf 3416479))) (node (node (lf 11215908654132681342992) (lf 1008911881861595190) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51132995624981) (lf 1130484879725854732) (lf 51132995624981) (lf 51132995624981)) (node (lf 893021) (lf 8560262102494514708488) (lf 893021) (lf 893021)) (lf 1144030862041055243)))) (node (node (node (node (lf 1597587) (lf 14630469656) (lf 1597587) (lf 1597587)) (node (lf 20669939748) (lf 9371900852629469298742) (lf 20669939748) (lf 20669939748)) (node (lf 52232775721031) (lf 1130488178797658132) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 6272586616372495335436) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 125359358771224) (lf 1543675923) (lf 1543675923)) (node (lf 11732696719620923899950) (lf 8634103149472806371386) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 140202833862875) (lf 1130512368859136032) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391789) (lf 999900282278887444) (lf 3391789) (lf 3391789))) (node (node (lf 1319067) (lf 119860995244116) (lf 1319067) (lf 1319067)) (node (lf 15369576645) (lf 1026943873765376072) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498697) (lf 16845832272) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277145) (lf 1044923081460154400) (lf 3277145) (lf 3277145))) (node (node (lf 102815948431523) (lf 8486403088396713525292) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 1117019166458445926) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 720650712538939400) (lf 2007269) (lf 2007269)) (node (lf 11543085063) (lf 7969885257028256448574) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 13221568645) (lf 954863182198259736) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669463) (lf 9150611981338590085174) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 1103503964429336596) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 828753600296828940) (lf 3326217) (lf 3326217))) (node (node (lf 696341) (lf 125355869110316) (lf 696341) (lf 696341)) (node (lf 175926223028256) (lf 9371846814931498893376) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778806339) (lf 1103490771363348516) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 8560009908611962896406) (lf 3522869) (lf 3522869))) (node (node (lf 15033958561) (lf 128657491050586) (lf 15033958561) (lf 15033958561)) (node (lf 98530627489893313900199942) (lf 1053958868151484500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355992207901063921738) (lf 1130514570432561222) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3408231) (lf 7969885242734605287460) (lf 3408231) (lf 3408231))) (node (node (lf 59926672416781) (lf 9150566939844758159404) (lf 59926672416781) (lf 59926672416781)) (node (lf 120959836651660) (lf 1103464381204840456) (lf 120959836651660) (lf 120959836651660)) (node (lf 17114783975) (lf 855785093397463048) (lf 17114783975) (lf 17114783975)) (node (lf 954857684640038923) (lf 1044943972181082182) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 9740205138888510980100) (lf 105558888153112) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 136352328261814) (lf 9371810782835944980538) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 137998776270870) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 6493947549655459119124) (lf 3293463) (lf 3293463))) (node (node (lf 12215050386) (lf 139650191573046) (lf 12215050386) (lf 12215050386)) (node (lf 869298094524989600) (lf 1026943873228505152) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 59930430971941) (lf 134701315129382) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 7010483408616565243930) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 9371999948313946046548) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114685671) (lf 1130531064717836382) (lf 17114685671) (lf 17114685671)) (node (lf 3252619) (lf 1044936279760633894) (lf 3252619) (lf 3252619))) (node (node (lf 846773498580123812) (lf 837769592020877366) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107619411) (lf 1130511267736879112) (lf 6107619411) (lf 6107619411)) (node (lf 1121530463204868280) (lf 8191237149027105013768) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1026922976333217803))) (node (node (node (lf 139275) (lf 981901273039798296) (lf 139275) (lf 139275)) (node (lf 9224227824150619963546) (lf 981886979388653626) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1103490770692259866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 828752501322055700) (lf 3244321) (lf 3244321))) (node (node (lf 10404369013426299748362) (lf 15033958464) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8338874188302428700867) (lf 8486457146985404858440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1103490772168654896) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 828755800662294560) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912192639614982) (lf 8633913990591875072044) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125765) (lf 1117021358502264918) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056437) (lf 7305586267904576503816) (lf 2056437) (lf 2056437)) (node (lf 3539325) (lf 107764488208452) (lf 3539325) (lf 3539325))) (node (node (lf 1369129474381430800) (lf 9150449851752004452406) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12544200349672429731908) (lf 1103469879031496716) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007261) (lf 5903624713299868942348) (lf 2007261) (lf 2007261)) (lf 123159932780555))))))
set_option maxRecDepth 524288 in
private def p32862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x792895c5ed0be2445287cd0f9184544a604e81068d931ddc364512781da3112892d0fd1845448e8829121841241a2324c7090db2192288fc2ed0695447602380c2a2370764101511983b2428288bc7650dbd18ae3158708a22b054c0d75113817202fc44351118e561892887c5cb221b17e43b187770ee9442e0318017020d442605180de8c5f18bc38a51078bd617c416482b6a20b16942e550578f0a1c8e3bb87228d8f415c36347658ece1d9287ac653010d1e2663d812718a918362f685f111e208243068789044118362f685eb12ba17c447882090bc21ad43c186c704d20a44482860d027a2522306c5ed0be223c42f5895d0bfa17ec306828d05220a6448288db05b209544ad85a5041243d411086bf0dc61db42e68431096e252287ac5ed0f1302e4413471d8e3a1cbc3c4460d8bda17c447885ef127e17ac4ae85e1126a16bc24b860d0f0a1ddc36490f48e1f1ddc387510384120882880c3af1a593fd60d78cee94930ae42f685f1149244047fa4af380a217b42f8908d02f643346394a498bd617b4524828f05322bca524c5eb0bda292414889fca2030a4c4f450ff8412087a87ec5ef0be243e287dc5ef0be200a461990f9814a041a87bc20f053209a287ac20904d11e063c1878120d543ce10482690d8e1e0c3b085caa1db00f40314fef9fde2f0a873c427014242fa3cfc1e903d63332307c3cd0796439a24cc811093204a42f788bb0be222c409180fd183e434c3074499902217bc45d85f1116204a424c803b01fa183e0918bc318d6039c0968c408933048c03190e1016a1e7c3d085ef117617c445885eb118e0a342f0820904421afc35a86e30f061e2c363826703d2422424c860e983f43b460f8bf702122ff260fc1110216307a872c20921c91a4e3b78692a04300f481050f18bde17b4679901f19e143be3af868aa1db3004611810f18d543ae3af8638a1d317bc2f68be5203e2f8a873ccdd203e336a85fc04f010e42fc06d50e5843e414c13450e38f061b1a870c09701262f1a86fc21f21bb419c2e550db80760192844d08903f53fae2bd85f91fd61d52319c6330c1942562bd90950e611a260398051028e432c0cd868921b31dc434a50bda17a1a2a86bc64b0ede190286ac08d037607ea869c03900f918ae043862b0ca9188632780868c37021c325864f0c36188431a86f5217742ec02f50d1810e0d0432790cf8ebe1bd2866c141035d432e0a3817c868f0ba42138346a193407c6a450c79902407c64146ab80b6000c06a46438c861dc435550c58076018a603c10b180d430e0858c928d631ac404350c18ebe196a85fc65b217b1d7c32746b18ca2403406a46278c4e1ac285dc007068142e6038807318e542de04d809317d142d63b78656a167013c015809101ce42c602d9087810e421c31a50af8472061a336c7510cd942b62f885eb059208e415b5097a12e1a1a855c76f0d0d42a62fe85f10bda078c0f390a7829a06ba852c76f0de1418e04390630c95428e3b8864ca143010c03e509f8cba42763a8868ca137035402d90998cae425e3b78634a12b1e0c3aa50938be217b40d550918c4e1a3a847c03900c51d263bb874882eb1a3c04386270ca505be0b7801902e942360a3817aa11707dc844c0870d52421e3b7864aa10b010403e50838296061a840c14b031141fe7ef85c8a0fb0bb41a7507b803600840b650798c1618ce3c086330ee71dcc2fc4fe18b4a3f8283bc5ed0bd61582362c5a1063a124c20a46318c621b12829d0530d8d055e0aa81570b3541d62ce844f0a621762839c40120e31c542e6862f8c5e1daa837c5a10c0941b607e8116a0d7169435c5047a08e1b1a834c22120cf1d8c35bc7770d6d41960fa82bca0c7186c830c70307a1417e2d9833b085541762de859d04aa1772822c59d2089416e0a88022a0b316c430650578c661b6c15f46c18f061b0235cc5e30c1918b635c82bf0c5a1b7a82ac78120a71e0c35a5051844240262fc90090d71413e2468604a09b034411847598eb215ea825c6770e231d9c38847218e421e0c33946658c5e1992824c7830e41411e3c18760a08b14b42ec50438b3a14e42ec504188561c3438cc7830e3140fe2f8827d04fe085c0d4503d8cee40ee3b386b8a073007400f84d2a06f056c0d4503581a210b2819c49306520ee21f1c3dd07c60c2c00a86e70ede1862818c48d07560ee2817c59f09e940b6219902b87b60ffa814c14f029a405a813c14d035140960a681d1034d408e153827ca0430e44034501f85ea0eba80ec0a30185406e80d8df106c2379a80dd0111bea0d946f250198d0e1dbc35442818be20a1c14050178be20a0280ac5eb20270a24302501186ee0d7c6f5500f8dee40363a8865ca01717e439a90098ece1de20a8c14f02a2166a803c5b9094d40162eb845ca00702a41f8500189220ef27ffc3c307a53ff61c68064818b028c0624ffb89220f022efc4510bbd3fe62ce85de9fef16742dc85dc9feb17ac2f685f115553fce1c780669fe30f3c378876f0e053fbe5f2846317e13fb62fc82bd0eea1ddc36e4feb8f061dca7f4c5cb09ce3f9e3b187338eee1cca7f2c5910b063f8e24886049fc3172c3058fdf8ec23f763c187809fb716a421e85cc9fb316ac2e64fd787d20fac0114fd58b9a3f4e2b6821e9fa317a4107828f04cd3f3e5118439140d) (ReplayFast.packedGroup 6 0x1aac6388cd5045a08a46368c03021230a484281f7199a09942f08c231099178604e8c7119aa333413285fd05b6088435f86e30f1617c42f58a5f0bc218220fbc1b1009a45340e98ccf195a07b401581f700b6332687586ac98db02740858c7098470424614820121091aae04e822b18f601c43e58091019e01343cf8d2f0c320094013802b005a303465d8d2900fa44640d883b3214e34b40f583c321150d1e0738091019e027402685eb0be20ae41a38227056e1aac1158c7b00e21e7c3e58d2f0c32009c015802d181a32ec69491190766429c69681eb0786421c0304619813a31ec0508071026a033c09980e7012201342fd85ef0bd617b402e86350ede186400a82e1075e129c69684b705ca0ba46948d2b14930dfc1a547cb8bda17c40a081471fe91e7e697835506c60dbc695911f1a511aae15c85f10bd60d1c11382b701ce3354147829310b10d1e0738091019e0274026817f18e201c489b86570cba1dbc3a886350ca20d1c04386ab195a1bc6015805a8d570244026805b004a009c601911900fa333c0e9879e868f17bc2c9858f0b0e17ac2f6860f19ca1584098825319aa458c15d8a49073e333c66e8563203e14620bfc0e701220274346834718ea05fc636914518e607bc84d417f81ce024402685eb0bda050c355872b0d1e05fa346c0e7012207ac84d4347809a039c89b86570cba1dbc3a886350d1a039c048804d0bd617b402d800502ff05fc069c4ff0ac102762f785ed0be204ac3e5809d19ae339204ed0bb023e04ac2f585ed22561bc4069809d078e0f342b085171a85034e2fd807300ea43c421384b50ff10276378912b2176047c0958129009a02746778c9301220d1c0698086868f44ac2fd85eb0bda17c42b08517096a33c42138b7305362a02069d0bb023e44ac64980d31845027685d811f024e027489380e72249027666486f101a642ec094804d0bde17b42f88107003a007c04e83af01aa19743a886510dee021c0f881891a5a13fc28b83471a5534f60f881e919f9332608f915a8de344ac06990bb023e04ac094804d1a6632a467b809100e607c437880871847193c3af865b22ad1bc609585ef0bda17c48a48c231aa1034e85d87cb023e04ac094804d0bde17b411390cd19ca34cc654912b0122039c67b807303e2420c664802b028a42cc02d86350ede1bc430c91491aa2407c1d78d4900420b84177818f002a34f427f80d306ba0d0a8a4c5eb0bda0f246a491438a2e1582866c7cb0bde17b42f890cd19af335c8a88ccc99af1f2c8a1860f2176047c64880e7025233548a4804d0bd617b403981f1010e192c327876f0ebe18d437a8cd719ba158427f834719b6142c673805d06f633828a1c02921fa30a287dc04d005a0dd402e4cd78f96183c85d804d0bde17b480f83af19b60b841778427067e0d7466b460f8bde17b430750f9857607fa866c2270bde17c48a18186a177049c0958c6722a604a462a87cb188e44ac62481f1023e3114048804d00e6021c327875f0dea192c3b78635009a17ac2f685610a2e2fe427f8c5718d20da485d4c23875e007c0834bf98bd617b428685608f97308c5fc87ca986717b42f8908d02f6433462447cb824e04a46118c5503e6047c62280911866164c2c3817704a601342fe82db189a0aec3e591549847047c02a8c2321f202448708c94a1f330cc08f81270bde17c487d81f32136449c07390f8a2cf17b42f8908d02f644a68668c92a1370134355872b0d1e05ec00780052135308e619811f025601342f685f121f607cc61191291952039c355872b0d1e42340bd9165a19a33da355c04d0c7a197c3554c23a1f607cc619811f009a02440448c0121fa45346118c9301c6027c846909f01a944a661981270252164c2c3817704a617ac894916511bd42f685e8180a2cb30cc09381290b26161c0bb8253023e04ac2fd8497096a288a894cc33024e04a42c9858702ee094c2f788d2a1f730cc094811f009a17bc2f890fb19360244073805b0c6a1dbc32b91289957158c65551638bde17ac2f88a31052227828b0cca1203e327a8afc7510da945766499145191d456e0489159812a32928abc04d0bde17c40739129a2520352619cc33023e04a4093804d0bfa17ac2f88c4518aa02440f98bf905b6429c15d91550faa0a643f55155824e047c622812918aa0aec0958c6722a6021c60ec64b0ede1aa40ff4bf9824e04ac6339153025231540f9811f188a02440268bf9010e192c3b7863521fa307401480ed00b52fe6039806f189245345fc51538bde17b41e583cd18b6407c62b4c33823e04a402685ef0bda17c411590fb19360244073805b0c6a1dbc3258657186607bc6779151a28606ba619c129023e326c0738091025634cc02685ef0bda43f4619809f01ae109c695901f1a5a01d41e58086a14f33f41158c4ca147005404390a30c391a663958698996b17b42f88cb5214e33a28a2c14d22891bae3af86eaa29f05bc0b8814d03c51bee36c86faa29b17b42f881cf0355435e86b8086a29705340b651498122047c6485147a22e0b02605c10b2232302a8a2c5ed0be2072c0d6512781c6449a8a1c01d020d45061648252a15f052c857513f8b8a097289ec5c504c144ee0858c02a27343ac32251378142035289ac265033144ce0398198a2630a4415e512f8bfa17b42f8912d835e)) (q (ReplayFast.packedGroup 6 0x5d42f785ed07960f34696901f1a5519fe32d8121025a05fc33f81f303d607bc3c48c9b19de1a1c67e467f8cb60484096809d18e2324466a81f103da333433f8cce8d5743246a84687a29a1a060858c0c8cff453489d467d86c60f3a32dc17f013a31040fb8c670bde17b42f8867d189206bc01083af18b6118c62391530cb601c402685fb0bd6158427f865d02ea07cc62a8123096a24ea0bac17502f919f60bf81f718ce454c623865b013a3104038804d0bd617b40f7856109fe05f4347872b0ca6021c32ec09518bd07de0bf812f188e196c04e8c4100e204c462a81f3024a31140488587009a17bc2c785eb0bda07dc15d8c4d0ac213fc2b1817d0a32317c347901f0e56316c32983c3010d07de0bf812f188e196c0988c5503e601342f585ed03ee302a32dc5ed0be205040a381af189107de026817f025e04c462a809d1882311c0928c45012207dc0f986870ede1aa432d81ff214d196e097817f024a3114048809d188201c4623813118aa07cc026868f0e56194c04385ef0b1e161c2f585ed0ac2158c28c8c5f203e0f0c62d41f780e207cc2f785ed0be230cc347868b0e561d7c32986d3010e0a741328c49035e00841d78c5b0786317a0bfc04d0b26161c067817f03ee19fc32e828d03e608ac129867d0d5a2bcc044865b024a1a048b38c010d1645343af8c930da608b232dc22b051a033c04e813313fa028411581f3009a17b42f8865b04ca300c0bd8141028606bc3558cb4980717bc347868b0e561d7c32f86d301b60a7c24b8347027a28ba579c22b0cfa028403881f3051a033c04e804d15e604cc4fe8c03028605ec347868b0e561d7c329865f0da6021c06d849b053d2bce11581f30cfa0134092868122ce1a3c345872b0ebe18f4369829d04ca45740158ca500be0dec65549fd851a02742f881331a4e343c16a834701fa2762356c1f70cfe197411581f3009a024c3564681845619f414685fd0bda049416d83470d0227f2356c5eb0bda158427f86ad030119f60f9809d0cfa2bcc34786870e561dbc329863d0d5232b463a809303fd32b604e804d0ac6321c6458095078e0dec043800100bd300e32d8265196a300c16a80fd068d300e67691451971196e2f785f10cb6278232ec09d0cba31ec0bf8c9b03ee1f2c0678c2314be19fc0268c031a2a32c465685ed0bd615842f7858f0b0e158c28c901f1a5a118c47e4cb18f96013416a8cada14e024c636c1eb0bd617b42b084ff02fa1ab680c81fe8cbb05fc6118a5f0cfe07dc04e812318d6197435681eb03de32546498c298402424a356c04d0bd617b42f88c9905923254049856109fe07fc356875f0d1605f48659128909b06bc649467f82fe02744268c230cfe31ec0918c6a984704940988c9a8cff033c0bf884d14be0ae40fb85fb0bde17b42f8865d1806308c0f581ef0cfe429a611c7cb00e201342f585ed1a5e02541e380870c9e1d7c3458c0b81a605f23abc7770eae15ea601c7cb014201c402685ef0bda300c0bd868f0e56194c32f80db084e34ac80f8d2d0796021c04a8d2e980717ec2f785ed0be207ac0f78cfd0cff33bc0d7914d00420ebc1de465d814207dc0bf804d0bf617ac2f88123056e089c32e867f03d607bc64a8c9315bb45341de467f809a028432e8ca1079601c433f465d8bde17b42f8901f075e327c0108427035e036c649865d03de42748464a5f9a66048c654484d83ee033c2c98587051a08ac129879f8bd617c446f86f185222322340c22b03e61a020ccc1b103311a0609280710d02327c652804d012a0d8c1e290628d030494038804d0bde17b480f8ca1073e19fe6528095010e193c3af868b22cd19f6644812518d5196e2f585f113da125c4ef41f782fe033c04e85ef0b26161c2f585ed0be231c46488123024a094c66a8ce503ee195c2318cdd203e0ebc66d8021084e06bc666826513be0a4c54546578bde17ac2f89163051e0a4c54a41f782fe32440928ce50c1e033c0918cd50b26161c129809d18e201c402685ef0bda17c40fb8ccd035e06ac01081b1075e337423183470402333c04981ed21150d1e2f785eb0be227d456e829914a507de0bf8c91024a33940918cd5013a31c42f785eb0be209940fb8a5f14a6125c52841f782fe32440918cd503e20494672860f03ee333c16a8cd283ef02746388071009a024c84581b1036a06cc60190a1195905fe1a381f702fe196c32b8227220e334a32bc34703ee05fc04e8c7101ce024402691370cae04ee3b7867d0275196e0fb8131068e05fc2f585ed0ac2159467281350bf6142c2978ce1096a336c2138363161105fe09880e7012201340bf86f1109a19fc340875f0ea218e432d868b0d5e016c073804d0006035c0738091009a01841aa879f196a343c0f790cb084e13fc1a88d008f3f02443cf484d81ce024409d479f83d607fa378c0e701221e7a0bfc17f044e039c04891070de232e43cfc2290c721d7c33f813a8de302746058c788453013437841f781ce024404e804d045207dc346884d18f633f489b865702161dbc3cf8c0d0c6a017488c802b1975213611481f701ce02440f9909a8d57301488c8cb08bc3080416d41f7845202741a380e7012201346388cd5226e31b432d8c0302121d7c61486d3210a07dc66681f1045b099414e4229826a033c04e8133092a0d1c07380910be2) (ReplayFast.packedGroup 6 0x319e13288e89883021c1748c410c99317e2f785f1151931562fd84b50bde31242138b62832b17ec09a84b503290a6e64d81f1192506562f785eb0bda17c45468b8b170e065414d8cee98a342f40434c4d83de423237fc7710dfd1aae2f785ed078e0f0c3554c47809a021c325876f0c6a017c0028174988b44641de4c418ee21bfc1d14c358bde17b41d74c238b1e161c2f585ed184530ce1b783ce94ff01c453f4c238ac2158c28c4c05a186301260ec22b2135302e6058d3f181f0f0c6a14c0b87920f146a64bf983da07cc6674a7f814208ac85f4a5f804e01e233ec5fb0bd617c425a8a9c8cbb43ac34b4085810a021a307c1b50c1d18e62fd83bc82ff06cc24c409d8be217b40d780210bde0eba042c64f21d6017a009c09d002602546438013012a05fc042819992ee350a042c085024a04840918013012a05fc895865d19ea06642f785f11a5e3564132842714fd06660bf912b0026025467a8085024634bc13280850242004c32e817f17f204941998095011201542f88d591826356c231842706d2353453183b3072d02168ad801382fe0274009808512ee3202042c013013a05fc89590b9009a02140cc81210246049431c8af3010e19343b8866912ee195662b8cf11a56028413280fe833305fc0098655026218e4097912b12ee33c46958265033119560bf801315e6027489590b9009a302c60e8709025a1b6431c8655010d021604e817f225642e40098085024618e4026812515e6021c325876f0e0619f231cc63903e21a1e4bb8d2a8c7344ac4bb8cf0810b297c09780fd181e02140ccc0130d0e02740bf912b217201345fc89771a96327c62b8cf11a860dec07381990d2e1d7c31c4c0f94be04bc0988c228333327c084810b186a303c88c908503323302611c0130d0e02740bf912b217225dc64f8c5719e234ac08581f1181e44648598cc094bf297c60ec68702fe027409990ad002625dc68c46398c72018252fc17f0026297c579c9771a920f1c6a14a5f82fe44ac0098a5f025a2bcc0f8809d21720134043864b0ede1c0c605c01302fe19f65fc89771a9619f46a14af38bde17b46958d33203e118c6964a5fa1e2118c67b484d8bf617bc2f686ad80fa006c022861b875e0ee20ccc145033115fe02680e701ad13d60c68203044e0ae414e401386661a1c0bf912b013a01542fd857f0bde163c2f685f117f2004c1e683c9078a356467a8c871ab635340988369075e34bc1778265072e13d469d83c114d2138488c8cc4802717b42f5856109fe05fc5fc809d225642e402680130c36356c1b186ad07a1186e026817f2256027485c85eb0bda158427f801306d21ab41ea8cf503e2186a356c5ef0bda1c1c384875f0db21bd432a8341010e0b8417481f1075e33ca009c68702fe02740098c7b215a31e2009c6870bda17ac2b084ff02fe2fe40fa80131a6a356c091812d02620d8c3568c6915e6357a009c5ed0bd6158427f804d06d2004c4268a5f193634bc0908c55084e3fc41a24a5f8d0e05fc8568123193121366118a5e80270da42f685eb0ac213fc0268c0b092a04c44268d2f002618667f883408027001c009861898171a1c0bf8c0b1a6642b46934c0b86d217b42f5856109fe013460e812d18162bce0508af2983b17bc2f68d2f07aa1c1c3af86f506820b841749100981704d4343817f013a04cc8568c50980f43ac3834af3809a039c21380d7201e0d124fecc07192925de2f585ed22850e860f882650022004c07f83a10339186e026861a909b34cc0978c548d0f05fc33fcbf90ac9196e32580868c1f0aec132897683ef34f40f68cee82ff027402685fd0bf617b42f881f70cb604b4090867f02fe31c46488cd519ca183c03880910d0e0b6c66782bb211606c40d58ccd096a1e261328a548d0f196c090817f1922024404e8c7100e219fc02681f719ca183c043864b0ede1c0c2b18ce719c219f61bd83d482ff19fc2f585ed0ac213fc32d812103ee027402685f102fe19f46448ca900e202443c4884d1a1e0aec6368141028e1a1a426c5ed0bd615842f7858f0b0e158c28c8d59203e0f0c6a84789810e193c3af868b0bda17c40ba90cb22c91a1e0d78cf68cfb19fc2f585ed0ac213fc32d8121013a01342f785f10cfa31ac04886870e5206bc0108141075e05d403a8c828e5342e4639814702e91a1e2f785ed07960f34863467d8cfe17ac2f6856109fe196c090804d0bde01c433e868722b205d41e583cd22c11a1e2f685f10282051c426467d80e205fc33f85eb0bda158427f804d0bde163c2c385f1012219f428d85190666407c3438141001e051c0d790f10796118c043864d0c9e19443b8875f0ea219a4345872901fe060414c849c8d0f05d41e383cb1a9919f6048807102fe19fc2f585ed0ac213fc026867d028605d41e387890ac6356a33ec09100e205fc33f865b024207dc02686870f1219f404382bb18391e262f585ed0ac217c41e583cd0f120aec6368141028e06bc87847899a22142c680467d813a1e24038867f009a18ac33e478998ea158c64546ad9956325233ec5ed0bd6158432d812103ee1a1c688850b1a0219f468446878bda17ac2b085fb0bde163c2c385f10ac6146466584b5203e45146a98cf908c60994546417f8cfe17ac2f6856109fe196c090812d03ee05fc026878919361f2c69980710122))) (q (q (ReplayFast.packedGroup 6 0x4c5f18be90ac62fcc1b0805303e244ac85c85eb0bda0a6c101911b03622f2c0a291350d2e1d7c37a80d306810a6e00982d517ad06560ba912b002617ec5e78195002644ac0318bce845b19fc0ba4199829605c20cac039007e0efa002c1750cfe05d42f585ed12ee15842b184ff000a34b43438d2f195a34ac14d8d34800b05d42b18977225642e40028cf31a9a32d469f8d5303e2014c1e2836120c500160ba85eb0bda06542b084ff0ac625dc89590b9035a1864116820303620d1c0f884f5000a06646528c9f1956023c174836118020d0488d86f3191e1dc40a28695226906660f881b112ee18642f585ed0ac213fc04c808b0ca2066432a803905d20514033913506aa1a6c37d8340800b07c40d88619010e19343b88695226a00140a28ccf0742195666281d9182513d64bb804f00a604bc62b43a183e21864043864b0ede1c0c7ff43478c3244ac649834719e908b60ba89770c3244ac85c85ed0bd6158c2b084ff035a0ae41d0826509ea08b48478651194a023c60046518132022c60946198792303a27ac5f10f4908b60f880870ca21d4436a822d044e335c0c343a192ee44ac6498cf518160d1e67c8cf101320a6e1b0805305d218620d6c013179e32545f48be317e607c41e1805305d20d84868419582ea44ac85c81ad1a5a34cc2318d330796326c8958977195a34ac0ca8053188106b60ba912b035a33cc1328d510bf617bc2f884b50cfa2a3424b8a80835b05d489590b912ee0e84340829b035a080c0d88563068e347c27a8099193113d6043864d0ee21a54334864b0ede1c0c69384630caa33c46458cf8868f080c0d8912b05360e842fd84b509ea021c325864d0ede1dc438186690d2a0d1c6ac8cf508c619561329135001e03fa1a3c3471abe322c6a44347a256118c1a3823b0caa317c1328c54835b44ac14d868112ee0e8427a81ac853707c414d8cf708c60652340c3c915e513d62fd84b5225613d46ac8cb119e913d68958099192632c465443a18bf612d42f8805319e209943ed41ada25642e42f785f10ac608040d68d5919ea118c63341ad810e19443a886d50c9e1d7c37a864d0ee21a5433485fb096a17bc0d68463127506b68958cf71abe09941d084f509fe145c6a48361068105d60ba818180260e7c5e1417582ea06046968681024a34cc231801317b643b40d68cfd197617f42f78cef03be06cc45d4681830205d434046ab807a019a340cc9b00262f6c2f585ed0ac215943cf8680835b17b42f890ed00c6006401c912f0359195e8628c1e830317f40ba85ed030217c40d581af029a079c355814117f2164c2c385eb0242158412984ff109a04940908013179a3fbc5f88bc100a2195c0be80a10456300a355c1750bda06042f881af028200642f585610e521aac0098bcd178e438402882bb18d91ca600c801317a61aae39485648c1f0aec845418182ea164c2c385eb0bda158427f818119ba33cc3078121024a094c62d86ab1aa1183e679814700a2341465082bb012e31b20c0c5ed0bd615840ba85930b0e183c090812504a618e40c0884d18d50606092812109fe2fe46668cf71892014423180a10456195c60181808c1f17b42f5856102ea17f42c9858705b6183c09782530c72339c13287cb109b1e7c2b247cb802617c45e68bd3178e2f0415d822b13b11e7e01c87298a5e019a329c651010d183e2fe817505b6194c84785fd0be2078c602826513fa1ca42318ca90c1e305a394c5ef0be2294c4bd82bb036a3002329c0130bde17c45e78bd3178e3fbc1328c74873f423c31c4175873e31ec63881f300a2320c03a85eb0bda17c42b08c8709fe0f0c329914d035e2ff40a081748ca7320c64383c30bd617b42b084ff184631c40098bc30ca6023c3cf8bfc8ca707cc0288728873f17ec56e8c89073e17ac2f6856109fe34bc66a8d2d00262f6c6118653181a1e7e01c85fb1981194e1e187cb00a201c40bac08f02e90e7e61180710b26161c2f585ed0ac6158427f839f19ba354c02881f30ca6094c62d80a104561e7c0a386ab03063544347868b024a1cac3af8ca10cbe1b4c06a813704591e7e2f685f119e606ac100879f11951aae11580a103e601442f785eb0be209940a389e113da060c24b8ccb0d1d194e6a68333024204bc65a86ab010e192c3b7870307aa0d541b6911f1a6d0e7e2fd8add0b26161c6708253184601c400985fb1912213431c8ce704ca0e7c5e6803919810e7e0928013073e08ac8478bc0873f051c02885eb0bda158427f85fb0bde17c44f489e103060ee41cf868f008a1cac329808719723252673c013211e2f3a426c5930b0e33841298c23002617ec31c884d068e3fbc1dc8ce58706447a426c201109933862f685f1024233848a681af0032018c0098bb902162f1a670c12f0bf6048425a8ce1211e0ef2658c265196133860098fef179e099462f4cdba29a18e266bc01900c5333e86b807899971cac32f80da99830ee465cc38300cd31ae2c9858704a6004c2f785f1179a2f045ed8fef18d532d66a68099194132c62318c5e995b34bc04c8c9a992b004c5e3809917d101b601f806c991332240f881ef19a932266448cee9923118c6934c8b86c20f52343c3c90d0d07de69e81f719d132260f98ccc9903429431a4c758576294a1a3c657068d31ae132822b13c131a628287570e7d) (ReplayFast.packedGroup 6 0x324e26484c7004532462b685cc991f0f9c23b4c8b850e1812644c48508d531362418c4c990f445c15f4c81817e046a63dc43518a931e61358c75a1c619ca638c4c509ed31b62f487730412438c1354c6ba21a1722633c1a304f5317e104826a98b7113c8214c5780ea01cc6284c55a21a1732628c4bd0a8931361ee846a82fb014437c90cf21221884005817c9893005c0b64c338c060ee2614c48d08f929261768a4898470ebc1778ffa983f0ba41b483411902017a60bcc8100b9304e01f8ff2981f166c0a88023098e05ca606c22b01a900c6047803100f11a5e0f7814704ca08ac34b4c0b8842036a1e9c4d107a5143e00f80a701520d4c28785130b35301617c82f70b35300e24883b898032b741334bfd85a618125fcc04120392fce1c3806697e30e041a64beda012088a5f4c01d01852f96167860497c70de402e863f0e120f525efc4c5205d2f6e25d84ea97af076c3024bd385c60cfa5e7c7cb06612f3626285509797082413343d78e120f5a5e3c493082d2f0e10f86b70dba0af25e0c50b06a52ef660383d6977316743024af3884e036a56ec6d10af52a3617683529503124c3024a7f82a205ca37ac05f212e1bd252fd0eb00bd27f631486b493db1404171834093b3010c0ee807c92f7402c275497785da0cc232ec65d00bd21362fc87db8dc20afa3e5c2f305e2166a3d2c05b21321b5a3cfc6c10d691a5e0ce869721de05ea128c0e70dad0926124858d04a11e0e0378cce8eff014462846338bc618ca1f1c5ab21e50f861f083e2830301440c0477d80e644d23bdc09518651de61e383d48eef07b487c477583e629fa3b8c5e31fc11dbe28d901a8ecf01bc52f468983de1a223afc5e921c91d6e2f490f68eb3004c7f74753808e05b23a8c5e320b11d361bc90108e8f17c481145df8b3a177a02fc04d00bd016e026805a80bb013402e4061809a01822a3c5e50a8d150e2f285428a8b17942a245418bca150229fc5e50a7d11b62f3846c88d3179c23444658bce11920bdc05102f501e60378078833701cc0cd40ff80e203fa1a1c05306850d060298340874b01d41d2433f80a60cfa1a2c0530689060e028818282fb01440be40db809e036a06bc04f01ad036602780d8874701d41d1419d80e60672304c5e30c11099e2f4826688d7179c23544678bce119a135c5e904d509a62f482688c17178c30547418ece1d6239ac7670e811b0e3b386c28e5f1d9c39a46fd8eee1d6a34fc7770d3d19d63bb86748c3f1d7c30f46838ebe1a0a32dc76f0cb51b8e3b786fc8dc31b8c37046d18dc61b4235fc6e30d7d1a9e37186a68cf71b8c33d47258e5e1c9238ac72f0e2919e639786788e8b1d4c3a647438ea61d0a39bc7530e6d18a63c1862885d71e0c175473d8f061d1a396c7830e791b6636c872c8e131b6438446ef8db21bba395c72b0e891a16395868487cb1d441f2471f8ea21c7a30ec7710c391ba63b886e88bf31dfc2fc475d8efa17e23adc7750bf11d563bd85f88e171de42fc457b8eba15ea372c75b0af518a63aa857a87cb1c2c1f242eb8dca0baa00ac6290029189631280148c47188c00a461f8c3e005230ec61d00291ca62ad82a7035d1bd60288c4c8daf028406ac04f01a91b562dd907489ef167c27b427d8be209f230bc5eb0c2d17662ce85d8882f168420b44798bde11e22a8c5ed0aa111ee2f7847a88fb17bc23e44778bde11da27ec59f09f913e62cf84f889f7167c27d441d8b42107220cc5a1083110562d084148837168420d45db8b3a176a2eec59d0bb90a0e2f8828284ff17c413f427b8be209ea23fc5ef08fd021e1ce80868da7004c87446a38b76411234dc2f506951a5601f8ffc8d1f004c5f8468b80262fb2343c01317d11a060098be48cff004c5f1467d80262f7a334c01317a5199e0098bce8caf004c5e6465580262f2a328c013178d193e0098bc08c9b004c5de464b80262ee231cc013178518660098bda89eb004c5f943d3899e008a1a3c7530d450a6e14481de83fb07b404b82bb03f908b638183d2835b104406641958e561b5a0c0c1f304ca4234150868b0ebe1b4a043c005025200142f585f1010e0adc6148195030217bc2f6893e830306543068005010e06020cac005010e441c63c80870bf600140918195220e17ac2f88131056e33b425a82010bde317c0c989bc832b00140c0c131220e3242043c087000a423c0918656810f0e7c1138cdb010d04ee3b78666810f00141648123010e080c84785fd21da0792043c013179a2f3c0f78180800b021c1cf822d0009034e00a91110d1d021e002811f000a004c14d8005002606b40698195225607dc002822d00ea049c0098bd321c22f045e3804f057643f45de80e102562fc41e580870276192a0d6c22d17c9065600281270b26161c12985fd01a60b6c12b40d3800a047c0028347000a08b40ca801317ca01d489585eb0bda25dc2b180d303590e862f685f1035d0656002811f03290e7e0098bd6832b00140ca834780260a6e1168bda832b00140ca822d8bde17c48854195824e004c5e68be5178207cc115818180ea014400985ed0be22fa464a83c3010e193c3af868b0302060c0a08147035e2f3a0c0c5eb0bda034a002c181000a004c1cf8bda82eb04942584005845a004c002839f17c900160ba8005032a0e7c4bb861900262f8c31c82e912ee)) (q (ReplayFast.packedGroup 6 0x405a902c07100e6317a901d03d044148062c6827aa3ff058c0e351fd8c5e3f6a8fdc44b096147e6108824aa3ef11342ee51f5803a005c0b851f384fa0a0c1439036a3e308d40c551ef8b86093c8cac5970a3144de07391949dc716641274e37a13201721a1c2e3068507f60d981fc828f051c89b4e2d9c5a38dc77151eda2da37228f5c5b30b5216bc5da51afa2da35f48b680e91b2d46761b191ca8edf46743b7474da33a37d43a68df695fb02fc57e519da35e46728f4c14303e605ea8f3c3e708f141b6242906ca0ff169483f8608a3cb142c1a751e382a606a2186c03706da138418651e1958a10d457251df8346077a8eec04500f9428e03880a12145476e21b843d16a5476600d834aa223169c25d91110b951a0e322868302cd475e249841aa3ab0d5422c513389060f741ff42c9859215926afc16d09f51a6689986991abd38b608881091c59474e24884b6a3a3162c2cc8252a39f1a140b351cd884e035a8e5d1cb06de0dd47df51cb9f4e0dec7d551c9891a0ef2778c1091de1471e81791c58b2a106a8e1c329237d36ee0f58dbaa3370d848cd4dbb83de36ea346c22b0d1947060dd8078a37f130c81751bd828605ea8ddc6bf044946e66b88e9906c63a6a8dbc5a90b9946d683485caa3670d8c7c851b186f23e1a8d7c36706c60da47e451ad8f0244128d5c5b90bb146a686e9096a34f196c116417f82fe199a8d2c0870d0141662419058a16742cc88151a39e0e0d8c78251a18ada08828cfc7630d6e425a8ced19d06f20dec7e1519d9f760df47df4e779cca39dc0858e0ea3370d6c6ed5199897a154c2735197897613928cac1f31839464e1ae8fb4a3231adc1124ec99d92039c7814ee186ba3dfa71ad1911dc2043c71a519182220424713518f8af215b42154bd7876e2f5a8c6c5a50c11462e0ed8202a3130a4483543a385d20e8a8c3c76322431adc10f4d65a242173a6b1cd631ade35840858d6c9ac7358c6b2810f1b0d358e08881091ac546168bf8dc2a30718b48814feb840e15547f551818b72176a16fc28904020b7a8bfc36306de3df28bec5bd04aa176a8bdc0bd080d2f0e1038bc2a2f327f410f5177a13a087a8baccc903f545ce14682529df73b0c6d780e71df545c66e480e91af945be0708d7ca2db45b407380ed1ca945b673980e31d71427e0c1909f01b545ae6c080e11ae945a62f7904e9e17039c78551679b963b440718e9ea2cb16f42ed51638dc21e2a8b0c6b70441457607380ed1cad456e05c9102a2b340748815157898614628aac39100d5001e31d86f706c60cfc003805ca2a706bc0d4915184224536143827ca2930b8c1ac833ea28b0f3c52fca5f0e0d00e601c8066a287006c0108fd7083144ee0ab8186a2730bf42cd513783de060a89ac32f008e13ea895cc870b9d44a63aa87450a7d34ae1428d2aa24f0e7429f5125817202fc44151118ec61ccc27247218e420462885c5f1050a1812880c5a70b9143f622786c499e70c1c67984030aea15e4275909d044133ce38987170e6e1afc67950fb860e43e625e84e4a1ef15ac2b69044a1eb17041558616a04b40945e650f387560efa295c4c30a5543c6398873d0a7d0c9e260853e862b0c541938022a1d30a4c15f4783804e1e0a872c0b50445435e24390d18176415a295c52b205d3fae2da84c11fd543362dd85daa197034476850c98a72176a372c6e5218f1c541ff4541897a1502861ce73217b39840858e08a17702f485cc22121671afc3b685cca15b112c20a50a789ce427639b86baa137081c05c8220a12f081c110508d8912181265accb50bf1421e80490fea0eb167c30250738ec61adc87f505987ba1002826c5b72099415e1ed84370801411620090238442407635f8716a03715540c9826b0a823fd63a286cc9dbf1d5439b84e4983f0f2460f4e758bd21bf2711ce231c673fd473a810f1c65388e7118ede8c6308c4318876ca03308248285011804e017489c87668f3f1e7c1184c9f993e1c2a7fecce907fd388e73181111c453fd6084810b1c1538de0878e369fe7054c0c44fefa1f6426406a41c18d6e1bf40e082249fc3438c1334f2b82b2056c2cd4d5f80e607a487a4bf185da2fc26adc2d5040535660f986209aa7024c04a8f2a9aa316b43054d4d9f020dbc7c84d4b9d360dbc74b47818f021d826a4cfe70b95350e25e84ea982f305c19f4d3f9c2a03ac6fd4d3da0ae119a69dc2570bb934de02380c89a6b027c0508dfc9a67012c011419b8b86166a0a2c1e9028a06cc0cd4d2f8a820a340c8827a9a5b40ec36f4d2b8546084413d4d2985323f647ef86b89a4f12ec2734d1f8e5a1cc2688c7110f0d03362478414818f033400b80c69a1f1c9c33d8c809a130c7420e4d058b2a40ba680c3e70d8933f61f3841499f311346734cf785ea0d3267ac72f0e9533ce111857709d533c62ec858909ed33be2998c7099db081c35f821e99d31c543ae4ce789160f9c20b4c578aa6315a670c49708d933761f3841a99b717b43024cd58a6a40ba667c7550e8a151234ec73d0d39333619484fa99971b2c81d9102998b15e41104cc183460a0265dc431096132e621a9072996b19ec08d4cb1851a09f2656c48d075611da655c6790eb932a6191902e994b13240114ca18b4a17343b08fdd0c11327e3888400993716942e64c998ec61732648cc910441) (q (ReplayFast.packedGroup 6 0x6441ce914d22a6163430b8e949c670ebc17782fd039613ec0e782fb0be24904719827523d938ce1d7801f0036032c0cf8191073a454c4a4923b03220e7409f8e329cc7425c69682c09c6746bc9078b9b146602fc1498e331cc549062dc9240a4730ebc17781cf07813fd68658545075e0bf417d92390b3e3fd4920858d0c264532920c5f1248148e60cf8545075e006c0b89238a483166c13a8616a47f17c4159922ea4730e74865828703ce0ed491c9233850e17c425a8605024648ca74ac2591d2a48ec4934e959292183c9078b9b146602fc1498e94a19715141d782ef05fa0e7486581cf0396308c91ec4fb247148ee9078b4ca47325240c8920f128947b62cd85bb0ac146be9078adea19715141d7801f023e049c13c801b01960bbc17e82fb0e52067c14385f12196079c61192350b3e40bc29985350b362a6e0338ff50b8209642298a9b15f62d4c440844523d92a6e8d791ed111e22941ed8a9a9a9b35346e4460f8c1e48de2a98adea46b0ebc911c01b02e1432e2a283af003e047c093827704f2006c06582ef05fa1ca414385f1073a074c1da84fb096a30fe61f84b5245e06442b286050ac216742be850d04a60964307855316d6227c5cd8a331706125c8654c3fa45e181461f859d08a6488c5a8522f8c2e15f43024729833e0a1c2f88201075e006c17d82fd05de48bc91a81e7078217fc2b2923704ea1ca42cd85098a12158291bc201033e45342c686171fea05c291ac5f1076a404c15292338b0a4532917c27723e5414e1ed8cb8972b317c82990fe8a8b12342a284790b06162c9158b951d553f8624684790b06162c9158eab891a0e9c2f7839d1fc23aaa3c0c7810b993f860c8855d0c0a185c0e681d5051a06bc00c922f16a223945e586cd0e8a151c2608b4e98db14cc27b4b958a8a48ac24684790b063f840e88eaa95bb13042a34aa58c0a07347fa41d1a456123423c85950b16160c1ec83a70bde0e740c8855d0c0a185c0e681d103aa0a340d78019245e2b7427d84f706020c7c28d8533172a2a9421a843316492a961ff87130e1a1c543a290e30ed6151c5e58569098217245524b95972a02fc2024b958e261c343a290e30a8e2f2c2608a8495bb483c63685e5152e2b745ca4c6d95062dd45e584c118d92b761048bcb098216cc56e502d860e40b2918c5390ac93f862a2922b091a11e449ac9350b063aae24685ef0c0a07340ea848d074e48ca600c0cf085924d62ca858b0b060f6424683a7246224d2554c45109612a6e05f8cb8926b12342f781910c0a185c0e8828d0aba2a6c27d84f70a660c0449a80bf19721014554870d04123f825bbc33b1d552a6e5bb8a9b173a30045cb4b7796ee2a1c05f85e90412099c36586d120761c442fc822309c61012600c5e9041216cc25d8c00a4673fd490bc3c1187e485c19852319fca06bc0e681d5003248be25883c10aca0e2c198922d8a661162915c48d08f2160c2f78c8a997316a465c52298d7e0882834c43520d1467e8cf8fd8a0d3081c05f90691fb1489e6438fd8a44b0cb463cc16b09f530c629a831f072d15165b68544984f1d948824b998aee08825b6c48d0f0529de81d822090ab1d043a54783823e12d23a7c6fd0ec64412307c5e5241e1c2c6678b4d207615dc3c145458c1e03ec24685ef0206049c90b8129242615142cf8605051207340e8811f0e9e3fd23c1c0bf04411d3e0c8839d0c2e16e42c485c10b7e13ec27b8301063e146c229922500ce09643a78c5f0d961b3438887450a8e13045a78b6d205a2c823a7ca7710aa46bc8f64545825212341d385ef073a2e6490b83c106620f0418092172426445407d8191036230fc0e6860500c61e0c88991250aa612f42a2874b0e9e1cbc3688c83043a09ac4754b99a42e0e740c880fb0252309c24685ef0c2e15f42e08c310c0a07342b2851b244a483c54b8b99146631e456f522595362e8c5718c79146d309e0949217242a17bc246859d0c0a073461351afa35e21c4219888ea4472e5c5918b6f017e0c1c2198ea6984f12341d383c1187e0cc23c1cbf5184e01443c1507f8a0241fa910c6d104d5333e2f28ccea43f40f4112521d817e486e2039219a03a0892618c201051230c290bc019035d48562dc8616a42702940654ff58aca149c2b04c79851e0f8a61fc565186f14bc2b04c3183ce05340b84783987e30dc6188c2717760f1c04781f30f05183e24681cf03aa01ec3074c6d9fea151a615cc2b18f217946408cb50ce6154c8718c5f152d183e07d85ef032206c4302859f0206183c615ca77169a30ac5a8460f817e183a615c55318d9183e09481af003a054c08f80cb184e308461f8c37186230ac02881f301320f1c3074c7998f22a6a907c5e50aa6483a908ccc50801483e25e8cce98f302fc1048c79023532d605f8cb4a41b178c2d28c54a41744342e751f3823e0b6a8f8c2591a41451604a91449a5316c469443e38bd20f8a888c51d2221001e04a80069ab301446ac51c18b2e47ca8cdc02f238143ee1b4919aa1e7154c87d50ad891a43ca670c3df19c11df60f8877c8ef302643bc4777812e1dda81bc48f2159350e0aa91f09907154c6a14c7385261d423b3c0890ecd1d1e1428746813b01c403a8c8300e6027463941078bde17c4083801f0bda0ebc09480048a97152c81b520985de106a903c4790b32) (ReplayFast.packedGroup 6 0x49bc2f189b7173e4924934923d140e10cc511523da4d248f2924c5b1249148f65118a3707b6155464f4b9f8bc60e745d18b250aaa1d543a28327173e114c91e49b7938a266c9428433136d4a1605f848724d226dc4b591a187b6468484b526f817e121c5d289c70bca15542fc86bf212e28e41088ccea4d314cc2de84550bb1495605f85f103a2123463789cf181e121c712924d886a10fc584523d8a4e31f434d86ab0c1d303e18f8535205e165c607523b8782434c1cd4c0f8b3e0c7c29a83c1205e13f42ca85890086303a91cc16302fb05f47ec4c25897a154c64184e70602146c1e0856500ee07d429f869d0391273e0e889cf184940a62f889d32052263a833c16320cd309605f848712a2230c0b1855702de089435f85f9018e3092919c0bf090e1234712843109622e5a833c0bf090e089490d86bd060219e41e08077023933a681190d0939f0744243839d2466020c91c85e5017e121c246839d139e1554385875520761c443a29097147e0c9c6748a3a939f273c4b690671a1e04d425a89c0a4730e7491c8487010548e691c89010206357a91cc211073a22fc667c5e5090e15542fc867b0e1640ec05f8225044215dc6678191036e06cc6408fed01f60a341415235817e121c65d9234a467179405f84872466154c385903b0eca1c4411282210af215b420284e10b9548ce05f8487091a48cc65dccbb1c4948d62f280bf090e28cc4e09009a12e15548045233817e121c92a8e24a45f16748855217887e3f62909c52321e5481e2da851d221d389e05f84871c4e38942448cbaa403114482151e1a12e25b2238c28508e130fe2d38c3ea377058c8c3c207043d44e617d9138a25346ec2fc50cb82be31f2833c5f113162734814c28517713f960b1822498a3008400d8c5099db33b42fc4eab83ea15926afc28504220a8c13e4c5185fa0bbc6af4729817e38920e8c287001a120491f800d09020a1c39481d096a3167c80947299fc2003424087290be20a1c5dc8b53020648ca394cfe1001a120414385f51d56067c0c883a718de0e745aa8b510b4a008c081872908f20abc1ec8595142e48941038b4d097a21546284fe1890e0032755cfe51c57040c23c4e27a49a3892567d1e1159d389687b923a9a1f0a4c8654ce98d4610c49084c85a0ce172263fc15f043d31f6261852709ed31be1f7810508f111c62f882a7245e185c23887478b1a1d1a61fc51d0b9530ae35e86bf0e2a17e42b8840496db0ac4552c5c10c2d2a6e6628404926b33a420347f187b6327a394c4790b32453213ac393007e0e62006c287001a09d43f88729076a0ec40f183af05fa158c81747f1801a09d41438729076a07943f88129075e40a491147f184f6085c91a47dda402185a3c1c5530df91ca6143800d05030a04094872885030a1c140827a8e53405c140c585191509e6140812904f509d6006848d050e07460819206839b179425e85532016139a0bec207230d020e2f284bd0aa644a2006c083001a493a041c17d091a17bc13a800d039a020c2cf8aa4839b1fc4038806f0fba320463a920482fb00340e6817c810712345b68082839b12341d38b6d08f2160c2c58fe51d5607340ea893503a2485a0bec19104ea01c4006806f1855020e23c8fe103a224d203fc07100de200c3fa8d0f1899003603f800d092248ca03fc00d09221e0a006c07f2456407c13a800d010501fe04183b124561ca408f9269242609e403f859f0be20ebc17d82fd024e13ec817859b039614cc29a8a9a810701fc91583af05fa0bbc937407f987e48ac80f827502fa003603f800d0002020c038806f076a0ec47138e2b1c4a0d5c1e887070dd60c2c06380bf1bf905f661f922b203e0a1c13a807f001a020c040807124720ebc177923f0aca322c2b0850d18fa31fc64284ff18de0d5c0be8340987f48ac61f801f075d30fe61f83b5245649a40cf8023250a072c17e83b1073a48f2942c19f050e48d40f34c3fa45649a49099285023e09dc13c82870be20e741d782ef024e0f040e78c3ea50b1ca4915c10324554a0e8818221040e2792940c521129d49fe09b889ea4fb1d342e6527b89261684645c5f1191549e683385cea4ef125c23252758b5e125c31952098046030c9045273963e49c6222889ea4df13ec936c1d3078149ae09b925ca4d3006c1d7526785122ee2932c0a50185498e08f84b2a4c31b443c5860aa4bf124c2d08c8aa4bb0a4c913525b89260c74061841aa4b303f462f5257816a08828a3d1470b99495621a8b6a98a3154c6284cb784c232da929c5b10526182a2a2c01f0036032213ac54504ea493a80cc5e92031411e8238bcaa4a30ebc17e82ef205d493e0d78021075d309e6138786a49b10d45b7524b840e27f484b52498526491e84b9245a0aa182a921c31f0a554906093824ca47717348f6c7630d6e1c3c90851bf8af210028d0d01d0801432e3169096a17b178c3a74ff58dfa1c2c3b1903b2342172a655ccab02393a5629491be9cc733a42024e338bae365a3b7d03b04491d368c887628c1f1dbc3a642758a8a1ca42f88191073a0ebc00f801b05f60bf417780cb21963fd40fa81cf0396308c27d92390bfe38cc74a828d04ea0acc157859b04b2168c8f6860f241e2d3451980bf217a398a8f6cae3174a46be15e91538db63f743054e95875e007c00d80cb033e))))) (q (q (q (ReplayFast.packedGroup 6 0x166a713c1631189352624b8b70999f12145c44cb1840e42e2612c5a10926442a5e1c52311ed2d760b188ba96b7121449d4ae986ee0dc41b28fa694ef165c13d411b840e02e4901811a948f3f9c2e449cf816a425a4c5cc550e1615b453b49738986149c817493f801a0f9c2458e2a8ebb48f4641473d8aa6262a193c9c90982169c4b289b883a3429c112407f8096011c20d400d801a01fc49340cba0d603ec658400d83a20034395800d00fe07443ae8309073a4922006ce27001a07447f0800d00fe0744667875d16da15744b9839d148e032c5744309890a2d12065c48101062d32006c1d101960c240e8807f01960c9c0068b52864f130c293902f06320eba006c93f0b4a01fc0e8901f073a00342fb8b4f064e1d2c3b291050b9a146c29084311d022bea006c5e500fe0e7400689ab0aaa1dcc39e9284927f01fc5aa40cb927e07444e7807f01962d2424884850aa6179403f839d0eaa003439b92551365032e49f84bd0aa6273c1ce8491096210c474a89cf03a201fc24884b108620e745a580cb184924fe0e889cf00fe2d1c5ae8b5b127e12442588431090a483249fc07f0bee24fa4e7c07f03a22f0c4e74cb984220a0a5e1c91f073a12140414b8785262f0a4e8c5531a9243e24e7c07f169924fe2aa800d135918761ef8b40861332e439540cb890a003203fc1d10c3a3f844e7861d16da15740e8901f073a402c1d78b870042007c00d82e105de333c03f817301962e5c5c3893f0bce0f7405f830913a140a62ab86fca0170744667875c9fd70c1c87990c70e712d9e1ed8b669fc3333c39548b382c622ca667c287199e48fa744d00b21f13a0e05e84009d030c7c1c94b8789062e1a713c59d1916333e240800c98df1e146374cbb8922442a65cc59f193312446454c6f8b5a1822628c2070eae3262607c49716d52ec621a8b72973302f4712461d83a23f8439589cf090e0e740e8807f1fc202fc5cc83af0042007c00d817301960ebc17782e10bc602fc243901f0eba25444e183098aae058c3858e851d063a04744903b0e220f1c0298309044615e4106820b0802187420f86f322912e665c98bad13aa179c0b1855722512d5e29c8ff8939f121c00681d10e56121c00681d10eba02fc243839d010617941ce89c10aaa1c2c3b9903b0e7a2e6429f49af82c607324c5c55513151d761d78c23003601f239ac49109611cae62883ae88e3109c70b426fa046101a136c72b0df107460e883a7091a31bc3ae847104da09bc4e7892711f215745b688cf135e1cd45ab8533242a32942b2828d02be07d45e14b57969e2aee22c84b08e6b15541ce84c10b6a14fc3a5903b0e6a461c0af8ca50a361414485833b123926be2ae89af134e265426085b512ca26cc90a8123096a26aa4b2c33b0a4210e455d426f8eba09b40e88927091a2db42ae85f1073a17945d89215177209bc23c83d912ca081c65c855521e22d5c2608c0e997317944d689af0aa612f4607c5b51fd525961ce896521e228625d8c39d12e62ba45234b9f82060acc23c8b7f8b16185a574c55521e22d5c5ad84c10a7e1d2c3b28fd9187e10c42588b4c948f26b44d989af0aa612f46078c3e92e728744b28a19143614742aa84bd02c6169c7f4426d8eba123463781d104da273c4b98b6d15d202fc2438e27148e2cd45bf843323412aee55d85cc8e5b1cb43b04973891a2db42ae839d15d225cc2aa80bf090e17942fc870b0eaa1afc3888745212e14fc2ba84c10802289c21a8a4295d302fc24385f10b3e18142999215235609bc21884790b2a13dc817815f0602486a4b9c0bf090e25cc84b86bd0d7e1c543b68ae907b632e4200843313452ba64dd9217132d25ce05f848712e6258c21f8e2495771da43a1850484db1d740e8839d08e209b405f8487091a2db42f88ae9173e171490a8bb904de11e41ec8bb12052155c0b1822518560c1c55d8aa915c52ec690a828d017e121c2ae8bb11976058c6679097178630ac0fa83072462245a667c22518560c1c5068aa9146d32ee05f848712e2425c615830713422aa44e14bb18be6155c4e8c9d112e212ec2da924a973f02fc243855d091a2e7c2ab81631c4e2ec452390970d761af435f8c2b0e6e1c542fc8301060e349c2b88b350a361004218923a973f274c65d89c295d302fc2468b6d24662bac51e8bab212e485435b828d0dba0afc09a84b5172d09b6243848d16da15742f88b9f242a2ee4136826f08f20f646678ae89fd7215429f4ae98bca020c4c58ae91fd627e2667cb6d0aba02fc2438083199e17948f089c912da1ad42609009840e16d43144b9f890e020c2f280bf090e48d44e69009147d1d762468c6f03a249bc2cf89cf22162e7c3ae8920994b13f427b832d194941961469064a50b0c9c5a7526f8eba12340e8839d116e248c49390f18aaa43c27eac51b0ac930965af89b516ba2d840b18c250e761cdc35f87691fa943c60b184bd21e2309292ac163184949260418922a47b42741124e958b4a1734607c7630e9214fa5cfcb9f0961273e24685f1181d1d76246875d0962273c2cf910b0be207446378c0f173f116429989b7840615923aec1d1091a273c243859f22160e7492a80bf136e2b9c2f1898915c62b942aa875d0eaa1c543a2832715c21a8c74a84310602101a4dbc0bf0be20744246925518de273c6078487073a) (ReplayFast.packedGroup 6 0x4d4a9b1c4910969408e868820920454d8624884b2a6bf02fc881535d894612d2836d06d207b40f48814c87990e172a9adc49126b317ac302535784124d5605c90b8a6a7127c25a528b850a4a2a696cd2d26554d4674e8dc901c63b3a9a7ccf7077118b610482910c594d36263831b205d4d2e2cb858904994d2628a859aa68f0a3c316534583120922980c4c902d213da922c559035d292e5258af4a3d7079427d84c9098a06ba613d1eb184d45be148924521fd08fe11f859aa2db4c0421a843f1561192e8b68d9722de35c224cc6690932192a32ac2090ca94d0e19d8b80a68344cc4c3533f8bd217945554f698bce17a454a4f2d865225ca793c1b31795391e0c88bca9c870f6c5834e3d826209f20dbce3d1ed2391c0db8f2c9c7b38f40d981bb1c8538f671e81b51e4d1956148826882ff19a4002817f0ca94cf62908958a64f131427b9327249b012c8175093a49a4a7a24cd093093206d433352bd8b2e053c95e533b83262e52624c01d18914ce617780229b07360c73d8d7701ce396299bc09f01ad3af610081e69b074cd46c180ed1d794cd607080e31b4105fe2f681ab02fd4cce61a8004a663093c096824aa65f35245c4532d887e2c52316c62d043d0bfe2cc859705fd292e556828f14954cae14882bea61f13142a8814d034d468e1d383b8830308ac0c04b67a346365a30ec61d16ce2d22318c5a50c62326a4ffc5c32576166a470d30f13fd232e14889da8de3238437888caa6530d841bd8dc2834f069c2a85327898a15448a584f6a577084c10a802291c30a4c14c88e090e32bec2218870a533169495d49ff94ba0a644ff4869a5322d4a42fc85f10d14c961ef849720bd4c8e24a8b40a64343fc53e531f8b32092a98ec2910526277a98dc43f14c54c661488266968b2cec24b8b44a62f226498ac497111d4c4e10d87caa62301240644a4f949e0a644f8530f85260a444f5530d94e6125c53a53078b7a4c1a985c0a70152166a984c0af04a54c1e10a824aa60b082410389e2a31b41cc882476f8ede494a613c5a716f92d06613918c90d321a4564485f968210d45a0844310bd21fe43f8435088622320e8c16303a1221e44384350886224a5a0cac1087a217243fc87f087a2ce244acb41112a110421b8b1095ab308c800486995aa10dc4345303887e111443e4b3f967e265c2228830967f10e421e882c934f269c21a84431061269e4d3843d105d221e59f843d110d4c0655784391581101610e840496832d04444843b1605225643c8433112913ae4d989bb086e20e20e2c16309d61a840e252ff873209d403151a182c646828d3c26104910bfe17f928e9e5f0f0c8d34f29897a14fa346cda71d823c8c7948f2f0d1a3be281ac49720694bf61ed892c96bf178c2f28b5ea5f70a4c15e4acd87ba0f6c566503587be40d297cc2570bb54bde0b188b6a5eb16f490052b5a56a1dca974c5af25d21822979c5bb08a24bc629885d8a5df114425b461d87ba18728bbd17709cd4b6618e83b88e5f154c2f281630e1640ec39792d8a2e7033c8b940cb892e032a976c43d114d4bae18b841aa5d31c7421644678af2119a970c55725c14b9e28e8d2681971d8c3b087231fba032c23352e58132418a3c0c5a50f014b8e2a9920ca5c3058c38584eb8e5e40ec112821f016a15dc275841aa5bf081c2d8874093a7155c2a989d2a5bb147484a8d268d3307a434c52db8a3a251a628c5ab18a14b6664183fb04494b5e2ab855313614b562218435111d4b4e2dd852d0bb54b4680e8404a59f4ad435a5179840e45e269ec5af07be125c69e86b8a59b125c63951ab88aa46aa965c2572301231e0b188c6a593081c2db8740a37f113c2ec50558e16414438891be89d70c04275476fa0aa461a0e3c1630ede071a744c5e51d11272626089c89a5b34b411052c78d6e198a962d139075d4b0e28f8d26a58343b41cb5023817a408a95fc04101914af6817804b02d94aee2e68fdf0c154ae605780dea56f0e7418083b8a56b412423352b388aa3fe211cc23904f54ac62d68b0ca55f007401083f099d302f467452ad8dfa1e1430452ab8bc617945db52a98ed21d0c2834b9988862e62953c4c309f131ee2d48c7aa54b125430b52a3840e08c2950c0bd10f1066e2cf84c303354a7e492852112154a76947827aa5374a6c9269298a5372cec5a9843915f54a66592843316e14a5e05e8e9ca52b16942d585a714894a4e947827ca5234a4421e844516114a464388439111d4a3e10b821900454a362d585a913e51d1e3a39284a5170a9c16c4b918bce17945c85289854e40fa943c5a90b56288a2a5c54b0b354a161538616998b33142334d2f898234bc6a852778862107291dc3d90af248ea937c5a90872315292bc205043d49562c584090bb1492624b918ca47f0d2c28c523ba4ae106a0a8c15102d948d61ef92768edf1dbc350523384220ac413e52178dba0b02901d0d3072d47860dd82249317262c2b38573217109161228282a34344147f4cfe90ec615dc89051778ada45da879c74d0b9d43c65b7843d1145431e05c927c906f25c484d8836a14f19dc33d903b0bf215cc110500b8aae4442740c5571d0124fe247844d09610036006893f1fc13f9e1ef84649fc3124c1d78021003e006c17d92089d2b058c45e4d0f817204dc6874e8182c633b2715c5c3099a)) (q (ReplayFast.packedGroup 6 0x16740978131024a04ac76b8ef31f1a08f434b8f62847b17b42ce871d081208f234bcf190d2e042c72746979f4214f46b48203039e1a5c7b64d698bda0edc5f240c580d60312179c36d1f75031609285590ab6183c0628de51b3a0db404c8dd705e6129c226871d026204bc0958db51b9e4ecc6c681f300e2378c6b48111018e35ca6f1c3b31e5e378a179c4a10ab60bcc0958d43875611f492a845485e712a424684a6818b04942ac85ed0b3a472c1bd8f1501220314302840f0e3a3d84098812f1f3a44dc76a40c5824a0dec78a91cb018a0bcc2098ea902563bc2179c603024a3c546a18e4d06620bcc17783bd0aa2075482f4e4d8092011475481111c99417e19882ef00fa0ef20b9c331004205ca6a1c5650ab631c40eb93270756129a38ec5ed0e390316092837b018a3c5238ed08118e21c740c7801900420cc238ec59d0b7a176c0c48d4300322f3a062c44d06f6472c2188559092a156c38e80ed01ce3aa476a804901891c76412881b103a20ac2d683db0c121c7482f541389222ee28bcc4bd0b5645e2a08c6e122614f1e1ed8435080139a605f93c69c5b38b4734540f889612da83cc0b9131541be2d2907898e741bc6394d2d841234b2a06c51b06d2472a73bc137017239b2717c10f1c5d38d671a8e76a32b16348ca540b9c021384706540988260cc2684c44f1a11501e301831f0a6a0f0427e9405a23215923a6c74d2209500e010801f0435500622d86b0a38b124c19491c4a45343e44e8873b0ada48a29ffc3ed2785291e2918a46a7fb0a1c0e793fb8252405a9fcc485090e29d29fbc023020a4a4a63cc32f18f14fd626481691999454e1489153265502de10680b704414fce1b18cbea7e3125465653ef8b424fb605f883e9a8b0d8c6a253eb8e6644842bb84e8a7d317fc1e053e7812a024c68341498286052410f53e5878a0f4286ec5ab21ba461a9f1ce9512894f862bb821ea7bf4f044d553dd8b4224829e0c55727814f6e0d18d2aa12b425427253d181724f429ecc37306f234e29ebc4bb1dbd001e04a8006a5434a845814e898aa63a22643c5ab190d2d4e05f8b5292ef167c2d08976a7ab110c45053d3888622429e8c5a1279f02fc43e5317a62e229a9e6c5c304a54f2e10493c9832609aa3a3c125023e1d1a9e3c48720a10bee17d8473075d4f169858022a78730a40958476a783058c7f453bf9b5a0d9c79e53bd881e11529ddc4930652105271ec12b1c794ece02693b2a76f082c110417f8bfa077c0bf53b3809e014c6bf51a18b4a155c8d053b18b4217bc2458604a75f4ccc1778004a42716944e84a47a42610fc523531f80921052820d02b07b64102133c299041e099a718c1a3025609fa342d31f0d0a38c298fc1111c61387608881091c392bc67b985011ea129662c5931e93f72bc452c829913f54e06044805ea2e30ab430b516389261072837d16321d13b7624386fc9cd711342ec4e5d9cba380a734ce151cd6042c73d4e5d9cba042c7374e319c6204247104685821e3b72341c02f03761a0c7b446478d0a191a732c02b00b939868b880f301ce3b3a11ec18d031208f40ab4e5f891e41ba6b6ceb306c63ab231cc1070c710a7e2d585a91405022e9d78135091e168425b844b089a104c04581110c9a04d425b84b51492042c885860520260a7c0958d6c853f0444085887914de268c9d89103059e1ad48718c5f036a4eca045d3af022204d424784b70826193422684b5149216849db860502560444085808b00ee01bc09a82b91cca39a47308053078a0b3c1618e5f1c4607b4329915f27020a7a6b6ce651cd20d8c6b653b9841e09a29d8d3b1024e39829dbc135091e12dc21884b5276b125465053b38256397a9d8c1350c954ebe09a848f007e12dc22580689c3f01cc0388e1ea627008400f9312a75b00f48178170a757130c29484f6a753054c0c340c9807603229d3c2f506a54e965738137114d4e8e1af83cea743013c0288232a73f0eac61451778912127c23c5161817a45827f4cfe90ad245da7f4cfe90b954e7605f939b890e38928bac09322ea017a317c62f236d4e661e183d082e7012c0b95397830a05b28fdc48f23f513ae4d384eaa72b124c1e05393890a1bf29b5c4bd0e6e1d149b584e68bc30a242f0539188a217629b3c43526ce326a042c04d01091ace0ab818a83f7026c0fd83d10e121aca9c7c421266d45261e2842322914e361e482e9067d4e2e1fd830aa3cf122c8f353899eb608ac7bc53878d6e426a952c28d25494e16049805ea70716a48595381844e0972785cf991f1214047ad4ed19da23c2c6e5537f891a11e29bec0bf212d4dee1048268a6f30f6c2155377864633529bac487080d4dce07180e11b494dc62f482090c514dbe35b85e9041218a437e848124754db604a809901ed4dae2a0815f0322077a9b4c2010ac94d9e3b1870f2055319e1438c66a38b471427d452b864614aa9b2c51703114cfe0a180d323d12aa62488aa8a5b312449774f298aa63ca22a0c5530a81493e24992d8a42f17ac83a4309890e0c228efc54d249d43e62a990f8a3370a1c8ef4f69811a466a67ec5e31ed1305e2f1933e8d63122c67e457f809e1ac2003c36f005a0172001c0e7000e0d8c806857f0022000c60b51e1807a416a0e0d1e10be606fc0e09216a3c31bf438586dd2076478416053538912) (ReplayFast.packedGroup 6 0x8ec704426d84da149260ec1251c2d30566fd8d3f18393046665937a98130e048f24bff97fe37741b18fb097ff0d5c1ae8df093c717944f14b4d888a2202553c44316991a1634290c293f727ec553828f14892bb65208aed051e2a8252bcbff13f20a6452b4bff85260a444f249e793f60a4c14889e694973c246cb80eb1d7123864708a4a97f73f645204a5593ee0a6452a4bd581d603c40798e5284f30a1c13c4bbd97a20aec5ec4ac9817e2b22569c0bf1115297e05c80bf105d278e2f385e9152119267648dc0833b09940ce422d812a297c9cc40c981ce0362044c201011225dc2ff82010c9203245de8ad2819308042ce864904b2032464b8121189e08b461693d10842049469246498b3a080413086489167423c1e046498192325c09080c9192e15f42c28123049908b632488b281930324044820117aa25da064c1350c92080411685a10192278a5f1d3650a2e00841a949e38bfe16741308ab91a4212dc4f14bd58bfe2ef6847869507812bfe21180d891671684064422d811208044bb4175878a4e8a044c59d0402098445981cf0c9216742d0820101124afc55c8ceb02ea278c22b8d2082eb17fc68e8095045a05d256bcd451aa908b602684ad1a4a0f1c11680730cb607c40918d1281132b5c2ff84b70b42192445992bf0402167464b8ab9011234748ea80ed01222ef47324ad7916619242d08201257e2ae44f18d210b3a168422b48b38b3a168410082611166031c55c48b3981204440878c97023e31da044ccb71a2222cc65b820115ae2bfc65b80890c9217fc10081b1078202542ce85a1202209849888ab901c604846274aff840216741308d1c95af16741308c08919716741308d1a8113080446580910112323488d8bfe91972f5456b835515fe076465e8cc311964fca57fc3550bfe22cc6618363077a1a6c65f48b386aa17fc45983c095af192410081b115ae330c651911b15fe40446084ad7840232dc5f1859d04022b5c2d08649040206c457f8d3720222fd4014805d0c7e1c2460a810917f530563bc812b182934461008be297ab2f5465bc20103b22f8e2ce8cb697ab0c049f44aff8b4203b469b8ab895af098464b46498c9216840634649803a15f42c2859d0b0608041308ab90c922b5c0598c4f02520934689818727de08ac6684ad78b3a08041308ab90156048463b8109192d192632482010b3a098455c80e301da313c0908c9695a716748f84ab98b3a09846164aaf817e206a542c175096d286e04a8be293c7278c9e84649802e080432449e38b3a4f7421a894a8c93018c4bb43d18c920f424bbc59d04c22f52465c04512ed22ce2ff859f0b42012c1de82ef06611dfe008833e8e3b4af40b746d78852208234bc557060e4d02216c2910526278a214c13711fd10960c48252847b0a4c4654229943e29f41478aca82932a2c516828f15ad03164598900814302842ec85ed0b3a03143028491091a401a062c0a10bb204942c58603096e401c060c12b273d028605085590aca12542f6843101822f7c0a4844d09522ee411485e3018a18243c2878b0dc2109411e917d03ea10a447b913111c510a62ce8c8b040508f624a86090f0e178c11e887510d621cc41e83db09764b22212caf716161094814899703b63fea212c48320622c1a11ec4950c121e14485870f07b64ba406890d1090640c450242298ab6246a0a4c0c10ab640c425340d3a206299a062c5af25610306095806d0aca049418084310142156424a855b01821134254871d094204bc09880d310ea21ac43d886d10de16cc06240d38bda10c42ad80d3160a2c745998b1307ba120c89985b30e1a1c6421680d1142216f41298211204629c2069c43103ea052406985db0c96168c05a86090f0a1c3c8998e430805034e0fa8431029216742ea8be501a618243c2878b0e1e1b848998b0715660f6c16092e901c2100a0a4caff15ee2be42d983df0c124ba43c580d10dc228048be85bd04a60844557913114c103062ad80c1094d034e2d685b115fe2c64505913322fa094c10887171572504453540c58c12344489940c1a77a350a050cdb500da15641a880c50d2e36d40928229047a0da41b08d9f0256363c05084130efd02862ac8351018a08a411e836106d21a5c05085d51b8d02862ac8351018a156c0978131045208f41b483611ba21a5c6da812b1b1e1c746db850104561b5c19a8429084a028403881251b3e0c042188053092a2a145228a1b03e618243c286b70e1e052420180c101a6060a542c5590e3a094c10a93110eff04246ba46d7944e2df48be85bd04a62b4c1088291150908a6097855906a20314114836906c23602114c12f0ab20d44062822906c6361211ec55906a203141148363047a04c46ea423d8ab20d44062822906c636d434b86d7045636e411e8dcc8daf15641a880c504520d8c6e6855906a2031434b8db5024a08a41b18da501320f1411e8db90dae04ac6c846d783e601c43ba833b0efd08a62b285591b6a04942ce8df51e3e02447ca8131025e04ac7d28ed91dea039c6f186d7201a18ec0858e511ad2446c1148f489bc7089c115818d1ec936d62ac8351018a01ac87d8d8d1f6a0d746fa4d8d86c60d5c6f046978c1e019c01f869706ca0d6c1b08fb08d2f1a5c7da83591f911a5e1ab835f1f6d0316062806b1bd6472c30785590aca))) (q (q (ReplayFast.packedGroup 6 0x4946ff812b1a6a00940748c0d07ae1982000ce13012237fc0008d610012382c0968129026237ec69a8e170016003c70a842101ae0324330400f800235840018d331c1d002e0018e0f01d2350a004ce13004a02140008d61001202446ff80111c0601440f9800b1bf604bc66b8e168017004470180511c26009400481f30c4243bc0018e0f0456060c0078d330afe03a470a40099c2600940018e0f0022380c03a8071010238446fe82f5024e04a40958dfb1c16385c005842106960e1c70a4001812237fc70980250022380c06a8071000200246fe8127025237ec70580e71c6e303206ac0911bfe384c01280850022380c06c8c471c2e07cc705825100c218fc064c7090ef102467098025010a0044701865f023e048c6b08dfd1c1601c40f98c46804b025404c8024810b13fc0018e0f010a358404883890706386470680c90006383c9d38e130022380c0288e1105ca0f3c38387050e061bac37f865b061a0e940f781eb1c0214f47028e07029a072c0d4409180060d44707408589fe000c7078e130022380c0288091010a33dc708807520c502460088e0303e605e4705825104da0242042c4ff0006383c0428e15033a03547068bf11c3206cc000815481ab00b40aa40858006383c1bf8e0d005a0214064c07501a9000e70980111c0601440018dfb025a049c09781211c1637f470b8dff03e601c404c80c91ac20d8c66b40c9819201aa0a9c35717a5032670980031bf6049c6fe80710022380c02881211bfe02640968e0b03e604bc70b835519ad000e70983c50022380c02880c91c2a054c6ff80990006109c70b81310256382c6fe8d3503e608ac03886210afe433c0738d6100d60d541c8838d1c3227b4706417586aa01aa001c1751c26054c6ff83c50132000c1aa8ff10689000e70981531bfe0f1404c800300d635820bace1302a637fc1e28099000635840648e150022380c28091551c31054e70983c50022380c32f811f024a048c6b08dfd1c2e382c04a84270ee9032670983c50022380c21180c91bfe197c08f81231ac237f470580950ee90326709809902ea03a40088e0315fe03240a94343845647a2136d09900c10946091812d1bfe039c6fd41fd949238320d9c0111c06036470b837d00c218d487590b51ab2382c09681291bf610841a14155833a00447018051216201c46fe8127025205520bdcf2b035d03660088e03025e04c40928dfb01b2382a0aacc151c15054e1158e0a81b344dc6ff40d5a74e3842012cdff004a3582064c12d025204c46fd8d35239a385a048c123025a04a46ff82511bf5004600880d51c1100466fd80110312061c06c936509fe14341138e0f019235840738dff1c12047c09281231bfa34d470b8e0b01222bca064ce1900c601ac01e803f06aa3834a0582e31c260f1413640118032018c6b080111bfe032460e4011802237ea064c14b1c0200ac0a98e0500e605546ff811f024637f41418e0b04ca07c406485631c32384c0a0c37b012a0f1c04240c99c0a380470381e1036622c2048c6590cc2436437d80910282052c0a98e011c0a1df40d881b31ab6381a048c18926ca13fc2868e0f1c320f341b480c88023358404880e701b2052c0a98e011c0a00ac02d86350c7a42d4313817b1c1600440fe8cb682f704a40bd83439a6a035a06cc1890a1a38649b28e0f030e089c27f83430a2a35841b485171c2e0f342928dfb084e032480780d88a2f04bc09881251bf600446ff45159c32018c34a803d254e502c4114343a6ca383c0c4850d1c3238541b28187044e13fc28a85171c2e04bc0928dfb1bfe00442118aff00c6198401f86fb0686383228bd3651c1e107c40e45159c2a04b40988dfb1c2e108440e419d9c2a34fc07981211bfd035611d8ca28193109c1a240119ac20244705804d17ee2fd4008822721063804015818d030e4ea402d84ff0a2a145c0a08e050c6a43ac0ab8e0f03e21be43498c1f079a384470b82fb025614f40ce8dfc802335840488d111c0200ac3d2805b1bfa18d431b812b216a1ba470b80c901aa109c21080111c1e38545248e0d061a384a688cd610122351470783691a22018470b8635025642d4128c2511bf9351628b90809a23024421383cd0006384a0bdcd110a2e05ea688c02106a605ee0bd8e0e82eb05d438486609947061c00e80de9817090c2cd87cb015e3f5c1f846f387860b941d240258de6009470746f397c6197a012c0251c321bcc6518e148de7009470c806b1c260e1c3798e0e8cbf380c0128e191c261bcc32f8e0e804b302c70780250ac6381a1a0c12104910096012834098170e24035465f8246382c09081f3024a047c6fd8e17045634d4605865f212246f46884cb7996e381a605cc0b1a873854699c3871a3747640324d11a1da3802005c04f0456002c31090bf21de003c0c1400b8012002c84f4cd7878e418a65bc5631c3131de0f6865a8df301cc0f8862088e31f2c699417b826211c2012cc771c0607ac02991551826385470682e321da018c70080250286384c1e2809b2292428c37c8dfd212205ec11581291c1531de2868cd703110d060908dfa84db09b41a046f39946385434a8e0d21da38040928e1705c631dc1e281211bf6109c19f86f30dd20c32651c51b066610c4646839300d5323601f806298ef0d8c1af83571ac2385434a8e0c8a4b) (ReplayFast.packedGroup 6 0x16a47794515891e10721ebcfd70835066628a83d6807b066490e814b007a42020ccc53503314a061ef8ac2a48f17bc2cd923787de0fb4011403d807a05c426193aca43b052c01e831f02e1066601e8198a3ff10348014d379a6e4c4427d51fd817235928f8c5e30bd22ab28edcab127062af28eac2870346078a8e5c487017e44a28d1c0710cb545160159144981f303c5cd5073a0e617228c2c5a115014566142827a9fbf3f647ef9252a29f04bc1294d7d801a323a676c5e319d9287601d93c49427058c843484b932e20b46be8962907f20fc509884b086a2102509c437088628aa41fc83f142610f450e5149824a185a188c3111cc944de9488b24a257058c60251178922274a835c53520d64c0418a49d3877a47741dc49cd93a627342aa8baaa1bf31f429390d983ae159286ac3eb0185430e9dd8595199940d62ec8431206942fe80e90588c63180c31846c7851e1b1c80750b18b5646d2642cc852205428e2428b148c8704740f68f690c86435284fc23d14e142661308f089ad702e442740e981d235aa835d06b205d2b4e05c8ad297872f0c48050918afe46d2835cc9302d613f282fc0fd259e440a134c0fd090a09a282dc0bf13b940f605f8a7c998b121408b86770ce640ec8248cc4992340f408b46df857e1b7436f86b70eca324281ad15920b1222605c80bf1111404605c9006a01f0a3c9dc500d8172121c2a4857920a13afe73e93731d7d401e09b8d2ca00300e403683c09fe323b42a988f09c03380464d4ae3a46e2b8a7ddc0bf017221427d3c28904c13e9603d80c29f43138c8794f6d83e607c47a64f6584c235127b1cae3026e228a7b0c10926552bb680e822294af295c5764f2f817e3cba7a4c58d0b26166479592449e5f0a64923442b87be125c2154ef38b5616945164d8d86c23632778c3a727fd38c61438e3082ff17c40bf4c818bc64b7a1e4c48719010e8e1e483a29c13123c70447a58b021e92771c5ed24cd054e1e281529db3124c9754499a1521262684c4931a110a6e100829a9daf009c9c04ed581ca4e3a613c5c5184d323e2458c8e9c3f01bc70f4ec9851244b24b2c5a912c932d62438cb49d7b16bc81a4eb98aae47fa0e3c557038d3ac607293349ccb12348d14c278b4a309a6dcc2891d7922566dc88949cc30a149444b9f894a2e7a715c2131c55394e29192809ca30bb417b841a9c9f0a149494e4d808e416a721c475075d38de2a6902697ff162c7714345868a2ffc1b3835f06b2376a1a2c3451c6e0dcc1b58de49c6f3e9c1bc8dd6868b0d147d44e19a30a3e1a3d2c5890b2e163c3d24e17a29e079a70ad0fd0b16316a709c1892102132427b4e118a6a1592707c30720810e661cd8a8d073130061ec8c01074938362278d009c1706140ae4e09889a105a703c48501fa4ad2702c28f277204249134e03890e02ec8fe93c69c03445c9954dff8976147c2824345868a3eea16bc28905ad37f605f937482e7012c0b94dfb866201148004de7a2220c0461f876326de1d824c7c5530aae263a565c0bf159507860f381e1050e06ba6f1c31f19a937565a18443112d36e66db8439260536de6db843d08862bda6dbc86b086a21b26dac49308292fde2098bf69b030124a044d7d81a227b26b4c1a502b9358620980c69ab711340634d598822031a6a2c091049d350e77e8ec501ce36ca69fc44d1ff134d609f864a9a3703f49dc446788ce185a688c5ab221d101638784050ead32de3aa85f90e6e1afc65b4cd78aae058c39986b7196f4f842734ca382ae16549cf4c47809e013407b4c41a0e6326a60fc3d30aa1307625d85b30af530561f38c0d87564f0a604c31f09f9301628e85a721bd119e09282d884d341ac3c286c90e46119c1344bf7809215141984bf5980a0d2a5f9c01d004232941984885817e02e44424bd3890e48725e7c045179d2cee1e0848d075e0eea57fc5bf0c2d2bce1478299157d15be385856f09c9292e14493b093db02e407a92c7212d1e96602834e8efb4c744f941c58aae07123bac55107660792382d32f174d1bee2ac901e89f3324c27c46f983460a1c0f2469389262ee2330c32b23ad197e09b912a8c7b07840f38603050e477c1de463187820ef4177c2ef075d152624385488c4f478c9e6457f8b5224b22a4c0bb193d149600f801b018514568ed851508862cea28bd3d5169d14568ed8b7088433b3474d80e31b8d0f5e1eb88a481e34d442108e5501e235f2210c0eb01ca35c21ebd2d511010e962c5859904990b5e10082d6868b2ffc1b78de6861b16f4920426d9cc2292a128c2090aa6058c9e5819323fe043c111423f840e4d52118c487017e4564203422d863a458a115c323083207f62ca8cd481970f7c06541ef846210843a841b381a210f4318419d8326099a0c1c1a30aa105e601184d1034a055e1d5855082ab165c2c4824a81b30f1c32d40d780762fca06ad29b1d3903262138eb0815f00b41b7822c8123055c0c44085898a13ea040c2ed181100962a4800e8023118c620400fa6fe0eba005c511269100268a691e30505000e10a80af047d00060048d6100020d540018d1b1c1d00260008e130006383c1bc836f03fa3852000ce13004a00041e38e17001203646b040099c2600041e18e110006383c0048e15070e1a6a004c0111c06384c00083c71c2e04c4705812f1bf6)) (q (ReplayFast.packedGroup 6 0x139a0cbc197053e2c2c55883e114ce15ec50343e182e6292c5328b072745065e5858ab126a2238c4cb855b21ea157424a884b01fa12143b987551c0e412487187370aea15e4234826b00ea065c80d8b2f02c64b9a0cbc5750f7a26844cf81970a3a465c1f0803709cd212e155884b21e9265e4718b0b26a23f6c24289970aba481c9a88e81133d15ee107855d0af5265e9a88a1312c515ee4cd912b16410a7e5858ab114c615ec7f38173132e0a7c2ad820f02c6087c60286b521c615745978b1927960f9c963429f853e28140b1938f0aba10c4505851d20e5265e14f85a1091e40544cc938f0aba10c44cf882d0a3a02e4642457b95623f9c5858a6302e61684558848f202a0a7c4cb8a6b0ab603f42bd83df161e058c99d457b81fa083c9a8855d0af644ac5974a6b853e4d44501820902c60f7c2ae8a0b09764b724cbc29f26a2265c4b183df0aba267c25d851d183a40242188a6a8af712f40c9857a94d71d842e44a6382e61684558848f202a2c2c4bc816314c6299424f855d21ea29ac4ed82071809298e0b985a11562123c80a8b0b08be156c5318fe7894643d2531d35114c625e45328a6d13b60f7c0b191789fb717ac0b98d7d1561379e2f58d7d85124612585ca69161616a4104887320ae4d52648c5eb24bd2ad655a8172983b16a410484bb0a3a3072586c28b0c092c1e25d85a71bcd2ac65588818956b17ac8c24ab195622ad409b813f226e116c84c4ab182e62c342428ab119222c1c58d4c9182e616842478ab119162c342428b07162e26642bf886f02c6431a583c55b093e35f2558cb0d090a05cc5588c9116352ac65868173160e2ac4526843d0172476a583c4851fb6298c5839183051e127c1468aa514053f6e09b843d0b52451c0fa85650a3647f4648c3e726a6047c8bb4c83a0ae4e245344b0d82e6123c2d093d1161a322c7ed8abd0f962c4405c82250d761ad435e8737209219e47f383011906156c59a4b0d82e62c3455e8a6f026e02e49458c90961b4f4458685530ab629b458780b926911c86390846a9fb705e4586457ba44215ea586d3510dfa1d8c7ed8c3f0aba2c329e8c173091e16849a88ab71656415c58581370b523f6c62a91470ec61adc9c480b914d2089464581bd13394f160c98540a75b10f4531528b81f603f49458b1aa4ef0c0405a9276a71f123c1f39177093e498a8fed1fd23394e265958b0b10e616a49ab528b87ce45da059c0b30cc2008a8cec48514c9425624985a10b364b1420483b8a0cf128c30b5057965621cc21e8b0aa0a748ec628486f963621bc21e8b06983b307484a86bf060246748814dfb82c622d2436c9db247225e23f8d40317e91f2e0b189a282e705cc3f882a70f9648542ad886d15fb04ac730486d854e4854425c1250bc11f2e3f881730aba1d1c94582a704ba17041088d2b21ea3fcc8a7454987b615220b9c173121505e62ad939e82e7244447b884b0b7216743f885eb20a6127c0b982110ab64b1460187cb1bf505ce3f8884b20a616742488c8b018e2bf42dc8d3b086205e4256817310da04dc8334173817e121c1ed84010e1a1c5c824867b0d7e3f9c0b9905726fa20f282bc13702c639b2829c2b324293f9e7fd8077023a04d409b93531fce21ba57ec7f115fa121c43981371616415c6748717040e19ec504811d16da01dc2ad849f15a940362ae91929097121c4258879017e414c436484b890e212c9a888950ab640342a9938ea70b155c9c2484b96564e24241884b162d486690c90d0a70b058c8e547f1a70a1fc4488849f27891fc69c287f110962bea3f8d3850ab6212c94d93ad090e4e3c2a987f0a30704dc05c91828fe3121c9a88b09017e1fc29c2c90b11c6243c2419384a78b48540919362a77b1afc60e53b18aba2c829d6c895273a2caa9d4c5590a754e8e2ae8b188d5b12443568ad4a73f155c2a989a0a71f1ca459a5389973221ca9c2c90d204620629c1c39d18653ebe21a8a02922b147448a4eef9f723ebc2318eee84e3167c9c1858b04e14e0e1d584c50aa206949cf937f206209cc196831927ed4e061f39031062e0cac08253518bc64d4448d537f826232b253bc1a314ee060a89ac32f226a106a55dc435162509c6262904f2062055c19681a504e2491a425c489093e2aea0bcc981105a04dc4254105a73e04140bc4af794064df457b53758862339c8b653518bca156c48b52bfa57e008c7eb83171b694d2621e938285c70b8c18553418b5608fa859c0bd21654cd612e82dca65f02e48da4fe798064d8c1ce84951fcd45161e39144a6070aac1294cdd89163372975d2ef04c14ba6855863527090cfe1e2833ea44f04dc91350b1840e33a2398c207216118be21a862f090e1cc2767d3891d9d4b7e2099310a59f16ec2ee52a989764aa2964c48f09614b1e07d9176a56b121473a519d816a1072398c43520551a9e247940e84a31cc439d90e30d4e1afc12851939232254c28f89569b1b36346fa91931f7d36368ce8d8d1bd5471e097812d2429398e1948493238d30ae61582210ae615e473151bf8a6e46fa958c5f7243532a62c48ca89edf13240a584f699eb33d47944e4580720eea046c08d1c92026c722408d811a023c7b742f386b60bca953cfb71f860d5c7e4528981fa2aca01ec03d0d5537f66fe80bf15d938a603780751c51487607e8d3c9de7) (q (ReplayFast.packedGroup 6 0x170c42781470b8a2684007855904c22bec5f185110aba090c126859314b210c43bc8691129929662d0851b072609d418989fe84871684121800b0bf64ebc1cf90c50835003e2e2884f028e156413085c30a36092c1248a59232a049c1a4800e88330c9420c839a801f003c9274b0f8076106a473c5a11fae27fa445c325073600ec20e441980761062348cca1092e24ea0f8d2d51241051e0f8884f0b8a146c0a384570d21051e0a385c5026204bc8d348598736423c59d4779927223ec94c829111cd051e0f885c508ae213c0a3851b0d232f8c97f414783e2171422b826103323e446908f97109e0d542e184ff044e3d6c99882111e923dac0a386910e121de45918f088c57400c6c193168953423c1cb41f1909e157458f855906aa170c2e2851b04c22cac0c28be3166212545268431095212b46508939175a491409881f1161e164c10a82431faa18148c5862b10b21a547fd4859872e4c44325462b911622ac26b885883e3325c6898d171a3a33ac0298099078a0f5403981f10c552eb60988afa9663156459884910b0a164c2cc84b5023e11e47ea8605166b080c0ed8630963f169458f4b318922171413085c3096a2cc4090824c9663048c25a4afb84222bea595c5c504c22cac0988b2f825e0922595c5c504c2124425a8b2382460d0258fc5a912712c7621c844510392c5e095847c909f213c2e2826108b64a4455d484f97861714526843104c2157453885a525320a4458b820504224d544274b178aba29c42189299051a328424a85c3049a04849b14b119d9a039c6e34b0f84c204bc1264b098a462512581c21123f22bee920800895db0ee45e783bc957f29ac6db4abd8a4623b255dc13f0dae3c22538ca7112352ace044820294e3148c4aa4a6da63e105a438ca6b10e10af675582bc94d7148c534c43f1245293639a812523a5216e432852310b5213e427852310ad284e726841a941f111458949ef9baa10d421e888a9347121c5cc49a1a3f60494353499b9736148c59349999156148c43d4997a5da2dca4bcc52324e1135e2f483db086a46dc26b87629107125c8c444d78d6e082487f84d70ead21e61ed80bd0b5246dc3b1870f0806138493e486d8b52315426e93668f9707b4844479f890a417a3c0c4a316d91d06242921c8db710f421a88828d8f0fcc8928e248d87112c68046898bc617945d645b18bca2a7a134c3db017e2bb4200422f854a4a72086c0d3141e04345928a6f041e05cc59b82990b622cac11782691636292c43c89a3162203443cf91ba84d30a6424280fd1a7a2c42117c20f26a22c0c24392a1045e268c3e5855717d908be1178b1b09120a242f786050b060a642d8937d0d6a3f74871875b01f611e424a86b8845f083c2d8935101fa0f743ad86cb0e8212ec25e8b310ab22cd2086c0d3157a05cc59b8a0f1a1e21e2069c0d3119a04341178689086209a45338b1f0d8e243c9a880fd0ee6154c2ab860d1afa266a134c0d3119a0434117868908621b0c134886f0d8f1d4467386b5139d1b0e9d6884e8d13326c3b187610d921a2414c93b90ea203f44cc89968d1329a45338689149621b2344c48f19361d8c2d09351233a40a44bc828919b64b8c536422f912a08ba134c299164609a2117c10d119a08bc14c92988967121c57d422f919a043464d87630d6e4df453041ef89260a2466d410d82e6246a069c173047a1e0436d89a1021a08bc53384310b5607bc24a82690d722c543c28ce70d6e02d406941ef841e16ac259875b0d961b44361878b03de2c22259c0fb01fa479c58a422f9936299c3b187610d921d449dc80fd1629043636d85ab02e608f44f78431149a043439a849504d21ae4559878526ea1adc4e7410d841e10c424785ab26a21b1c5978135096612548d686b90a3a1e143c386c90d86099c9dc822f021a2f2c81485530d111b1e60286c71426265a4f7cc9b0ec61d843648b170ea24ee45359288934305cc5388b27157e2c3c2188c05057e1b1c36e80fd0d6e2c744e78ce68db705cc50889db13de26847e789a108621b6c602932a8db71b6c7ee8b2323112686700813710791e063c089a115764a6c2188a4d22da10c46028b2f8b56454a526ca4d165e301609a91d297971bf43c29252965f31cc591c4950e692aee3c0817315762c124d0c9a10f031e040b9823d25322c3a58bca4d24d6213a55bcab724d621ca587cabf244e21ea3c0c173047a28444ed89ef0f02380424a813526c6281a585c13126c5266614c8c9b0ec61b2462092391796057c55a899895e7154c9b54ab583220a6a558cb15092e2c22535cd29140a3802532c13526c5281609a8a0494c7110c8594a05892a4d8a3a8c2991fba438c3a88495140a4ee2509cc730d8e1254502c0fb23cd1d7e14c80fd0ee6137c3af477381fa12143b990e30eb526867d78a00932f03f458b47bd890e121457c423d847a27bc11e8af3149908f684f828f047a28422bdc255055643d48be8563024a0b721f0c2b116da156c14fc211025e04ac0048252832f049c1294179889a24420b9c173032e05e2128c4a5242a04a48f341979222128c49f4179956205cc6128179165629bc7ed89a30aae1f2c2ad8b35097a094480684e682f32ac40bc8285156905e658581971fb605e20cbcb0b15620a7c0cb855b1096299c4cd93b1164612ec28e816304a2) (ReplayFast.packedGroup 6 0xaac87a812f0c552eb619484fc96570cbc005832916552af618c902e922b130c8ab82ed247d0cbe48a803d001615742e085eb0b3e0cbc278804b06324aec2cd82b50b82185c25283f1003a0624984432f8ab6146c81784c7065d2456005851b181200f43bc85c508a6002c01e8bad0aba146c55e929f09ee24545e580a302aa098494b4bcb8b8a00f4005855d099206242cb85950b3e2cf25d6c51b0aba13dc26481890b2e1704155914f21e92cf62e085eb26063d92197c51b0aca446459d431b86360cba598c329205d2cae28d84fc8727407c1c9431580420c52591c5e512b90c5600f801b0629239e22b839885870b0c302432f89860cbc4734a05898a378a01ec51b0016281401e4aa78912284a01ec00b154e00f258fcbfd0969284e25084b4874b005c1978a1307492a9e28d8329205e25cc5534a138a364d342cf902f0b2a163c2c48a1295f70da41b08d74957b2af46db48718b3e159424888710ac231c40eb8cda90e31594100859f12e631f486f831910e23f8a55ec521087224ca553c4c50ac100f601e85c508b2293218ac51b062a324c8174a63a0e20ffa01ec03d0016146c502c31f17be490c2b049599862010c9d383ba911704dc45047298592028c0618047074918ae28d862b205e012c95d8e1304a518ae2cb8a04874b146c27e84f7065e324a16cc597111500f694883a50b8a00f41308aba8593372474e80ed1e11091e355806d09f9055640c8521104900f601e862b0a36002c1d28a59252225640aa82c9048e41f4036868b14b2167c2b2860f17ca12343948ca0848f296494884fd205e1324123816d02421782123c0c7024e010c0908e2c82ab146c005803d074a29644ac815525220c6419692bb024e031c70993310b16091c09782d91f2e180c23c8e9d0e5214844424155a05e13240c482a902a929661948d052775256601e862b25220e94005859f0a36256416480c714b201b4345856505aa2f946c1848d262e328252cd02f0b2e1624502c4c90849256643c851b12b20c6419692bb10b2162427b816d1ede0aa4124495989fa40bc95e858910b10b2628d82c8922b146c477c4fd06323292445d2bd09ed21e628d936890b3384c127462ba67a246a01ec5c5001621644b98c7d0096130c2e1859f0a360ca418c8453253648fc95d8185007a491c011868b094e4c2c0cd8c0b016204fc3158f211d6a042477b47298612171494d8ab10e522c12438c5fb186a159488d83bc90b325cc63e804b0986170c28d8319247e06149b4816c909f40e498547798b820ad483346dba24e445a348cc9b0eda1b843b186c90522310479391308a231b6c9e98b3c89af451c5028ca08017135c3bc878100150d062188a4c8017002c1a085111046240428b851b026e21642d286908a23002c28b83410a3a240c4128137109e10f4288484f8b4a146c34844d780161de426b8823109e23b242cc43d1261213e4a785a702ba29342258a631245135e005877902ba1474477851d149a112c28889250b52135a348ceab228d0d063bc869104220a1471e813d26c50b661a082d88d231de4005851b02ba1a44247844b11164bfc0318a8d07351a463bc800b1fce1a423edc2cf0ac9145e28b89548d232934218851b26d2445c2b083ab027a33f49b184950d2232844aa46918a3a144434889250a9220923bcc00b0d4d16c62f485b08d4f4b6c4a244998932251428e8511124a21e441246918a3a155c4604627981e2e0a28bc51d12b1144628e89328933145c28e840d954e208a0aece53122a394c489400f957a238a005c00b018e0572005c00f02ba146c2b282a926d2124c005824ba10a0f02005c4930b42170c024840d062e4ebc95d8be50016092a20cc3e709164f0a0aec00f0a364da42ac815d0922090e09e84b509421ab20aec00f0a3615649b482ef001e146c2ac9369048615740ae8a71182e21c464d87650b8a2c242598c83273e1c2a0aec00f0a360aa49b4816f0ab2090c2e2815c8693154c461415d8b86146c22b92ff06922f8c42c83212576057412980dd0045090e2e1824319ba458c8eb85910b2a16642ac909482bb13340ae4325887224c2177c21105460c92121c00f0a364da42ac824305de124c4e94243848615745388ce708624ed4245800f074a04f425a43a58b8a116a192cd5f1a56049c313415d830a06ac0ae42758b860374126424384860aa40074243845a090c2d085c304ea337492791d70b2216642ac92c484eb16842e18313064a102495d93af0b35090e2ca831d23ad09062d085ef07ce166a0a3d1a5093103de18e8392801f003c09881470aba1714427800f024a1a9c097849504c2170c124934b049a0e945f1859314b210c4650894c801f171442781470aba2c7c13085a10a36003c14689a1048610640c282410a223f5c07b82748a23146c2b2800b04060e7c84790ed225d106612185c5001e098428d812d23dd090e2e1884f028e17144d0800f051a157458f82610a360d245f1812d049e2ffc95d841901ef10c42e692990eda24249d287da801f213c0a385a10b86146c00781850a222f8c07b85ef07ce323c245859b042a482419288b3072d03de2e1884f028e17144d0855904c2003c57d8be3030a157458f851b04863f5c1d2832504ea033c1cb843100aa17343bc87610ed61c643328c010d224c5c9d280f68487)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e444949798d360012314c4bd13a20fd43144971890a2a524b0c487090a28524a8c48714f124e69408ac0926b048c30b4909a50e443a46fc3df092e381a436c2a715fd216e2438b4e8e5302fc9e344a9944a10f4423416d840e0672044c31d09261b1411683eb1f4a0f02007c16d0112003c28d8493063a493c1e093a709510e4e19184fc862707ac8ba416d811205b4007851b0626180c2b281db063a0f02189c00b02da146c9b4855d06260adc04483930b8a096468a9184862705b414385f1230a0222061c0c300460c4c1eb46c3825e04b430b46a78b56169c51d42bd97622d52044c00f0a361cbc0b680890aba21e415e84a30e52146c2ae86c30aca07d4005803d14ca451a15ec55d0d4d02260b6851b10b60af42f8828710da15940448fe290db002c2e2825f03e2115c55d41cb839609e215ec86d00163bcc1c982bc90db24ac49c8e0310550af62e292990c16217c3c586e10579216e43c816c857b146c15e4859801a11ea121c9e713f505b628d800f02da1bc4121473d9c6a140472e8e1d1c5e3b6a121c51b001e090c397cc09063e378c2b29119098e2cea24cc48d173d090e12184988e531ca428842438a36124412189b6807b169c01e449982da1262394c51d124a110c41246f189260c7492783c1274e480a361c9010d131474481462b890e285a2e3c13d1425135e26b896d0aa625c226bc5550aae28f2259c98f0e7a2baa1c9c00b0726242447a828f11bd0e4e00586f0845f0a141174349a5ae26b42aa8b5882db003c921800f02da0d2424388b7134222f21a4c00f06920e4c243848512462514361893c8727003c1c9843124710e4e28d8a4d07260e9624389208693003c005851b090e0e9446a844b072505b60b684b3069222fa259c5550aae25420b6c16d09ae16ac007851b0aba12cc62a8431149a0e4c0f844d7801622ba0b6c00f0a36157425985c708620e4c0b68e81040e4494828416d82da135c1d24393863a493c68083928b8f002c9068c550b56237a26bc00b0e5e235a259c5e316450e9600588ce82db002c46d403d8b5216ac513400f801e00f40b6851b074a2442007c03d001e0574290800b0a3629647318431016a467c46c43a5865215947fd911909f900f6007929f007a0d049ce403d807a24420cec487017e09ba0c2c2ad0ac105b6007815c82ab081c734403d801e148401e8431087e29345a7403da73a4a7c007c03d0a36470c0aa800f007a002c2e280d30be20a1c72f891082ab146c01e91c3033a0d040c2800f001606740b9816d02aa2adc596416d82da05cc5048a0d142212f464d87630e921b6a0cec00f12210616007800b0b8a034c612803c82db4e7c4ce85551651003e01e85a10016171428d800f0aba06742478c8b030a25cc63e9301074a057c7eb824704ba21e41cf8e5f02da104c58e82b71ef21bc42594185801e157443c8523030a29c45e183251fbd05b63018417086205b4259419d8a36067458442a5a81a43ec6eb836d1bc908fe9948dc706d23e1a007c51b001e06768e1803c801f15740ce8341001e067415285ab047e216c7ef8998854b148c005851b13f229042d28565149a07d421884d6833b003c2ae8523138225e4005852314661a240ce85ab0a4605f40de8c55133616ac658811324ba2b7a0cec00b0a4628cc4cd85ab0b9a1db437092fb15bd003e0078431149a25e2007c03d184a003c2ae8a7082971694305403d807a31f40af814b033a21b4485419d801606720a5c03d029631f40af855d00160a9421f843522da280c3b78b12854b00f463e815f12e60c042ae800b054a12ce0be88de854b121c2d28c9b14c61d8c2bc9120833b05f4467416d8de24a620a5c03d18fa057c2ae859f001618ac43c814b160a2804580899502da461c500416d8aaa4d4435a86bf21c617e40ce8481221629820a5c03d18fa25cc025851b054a18ac2ae800b029610c42e38a4d164e281c7978a668297146c01e8c7d12e6012c0b6814b0c56057c180855d0b3e24542c384b30aca124449a87288967002c259817d10b118ae43c862a90db10e448e462b807a21b4315855d001624ac4678927116e23942d2829924c20672315c879007a18ac436cc7d12e6012c28d82a5a2964af4152915890b3305c42c886c8c5710fc005803d0aba25cc1808c7d02be05f4315493589422c7a436c86d13d1216649a855510b124d6436896090b32164436c2091bf9216682d89348e530c641d791168c57305c46d88af0aaa121c05f8934807b157455f8a71007a18ac43c8729030918ae291890b14e2002c77985cd0ec61adc291800b26a22bdc243886c807b18ac01e89128e533f7c5e1403d8c56002c779803d104518ae291939f26a2242c486848718f505562918154865f16ac10380bd088642e20c2c00b11ad00f62918a6b007a248c10390ba82ab00f448992391169003e00585c501a6148c007803d12a222fc14c8193208e326a01ec00b119a148c46b400b865e00f400581550646146c2ae84fd269a0d4c9604155865e00f42e085eb0016167c2e2851b165618ac980816b269a061495d80231fae166c0c484f1167a028c20d848f02a90616261851b269a40bc91f8185063518ae595800b007a146c95e877902ab00f4005855d02aa0cbc28d934d0d5617042e2845b252218ac130813f0e522162315c55d0b82) (ReplayFast.packedGroup 6 0x4dc08b428f851e10b452a4aeb832203ec65149839ada35e234bc69713052ba618e939495c71e2c6a84a3d809201047fd4549886e1522317d3fb04f508a611481490c5e23821bec37d147a35e2566c49319b5069e67b834f0042069a558cd9715623c0a528c4bb0a0a347c273477d9a2228ca147ca9d15ce0a3c51c41a7899e069a0a4c1490efa0a6498e8a50957f178c9564abd8bc6179c5a542f385e62ba455e8fb506be3eaa179d2a705e63ec41b08fa8957b0dac1ac8fbe949f121c2428b489093121c42442298452293c148829313b92aee09b8ae4956f17bc8464ab186ba3c1253bc48b075a4f0a538c3a90aa12826504837694d70d7479e4a0994120cc2532c4631bdd289e78f83631e310df675f80ed01ce396a1bbca65144e0df41b883771bb5299e1e683c71bc929965138a6506e60dac6fa4a659bc20de47da4a27944e29941b6836f1bed29966f883751f9128f69b98d84936326c451e4a29945236ca531c0e31d95273e4e7913694c33f5c6da49cfa522273a1dfc493077d29667ad80eb1d8928f67c491b31b9128a67aa83631eb1289e7db8fb106f63772511cdaf1e8a0d8c79f41ff9e620d8c799405b83fe332402d4a13807a31aa504c2ed0c1d281e6d58dad06ae36a2501cab1164d27ce67a9198804f00a40138000854b0a946c649398d0e19f41ab867e911b223449c837b06da370249ccdcd06de3e0a11fc23f1271224670c88911dc2371a4e7c8a508762dc24d8c9b11b8e0d7c6e149b186ce46c249ccdcd1f2a0d8c7c64909919e034448e48ad8a524332448d17f06ae3702446cf951b8e0dd47bf45758eaa1cdc18384e50aea3ff243bcda51c663682396c72d0b95010e8e2832909260f0402183d727ea01f2437c4851695219e2478a849093121456148478e661d2487c92b71e51211618e8a08908712145c248418caa3d84881483f93e220fc94685c9017e1d8c38789f1278e27ca41fc9f1086a27ca41ec0bf136115be2e587630eca1ccc2b7478388723812377c0391b65188e2aa920a89d712145c144db94c210e453944a9a74e0e521fccacd12710f962f2878283fb085c0cf8278802b136c00a81fd109210f451441fd8b5600540078a0710ce172c3b08fdd09b610c44498887131e21dc4518d010112227496688ac811317ac18e8a092309005626d85c5002a20fc1f280150112136c2188841087220f40fe884487cb0054044884709b610c400788410b52154c2f289d1221e0c0424288428113005426d85c5107e136c00a8089088a10f42188a0303fa288a044c4db002a003c222843d0862280c04484851a022882044c4a90aa61794887803d0aba3bca019cce70d6202d41809228802b16ac00785cb0ec61adc01980150bca136c2e284eb0aaa344404483f9212d02260198a07103500ce26d8033001e10c486e815f218500ce26d8a07001e16ac019848f0b961d8c35b84310b8a284c21c83e50112415a1f2c9cf045907f619181fd01990b9e2428b628113179421885c50aa627448878301090a1ac44378439111900ce2f28431128a154c4e883010d62443c2428898802b136c0078909011216ac2e587630d6e171486e909702be00548928a0d112900562d585cb0ec61adc84b90dd00661d84360820727421d242f28553097a315c4e881611dba34443ab80b7090a0b9c311801507ca1bbc21c830a811316ac00785cb0ec61ccc2478431040e46d405a841d060243e419486b70862171444884390112415a484ca070b56136c00785cb0ec61adc484937d110124262498908942716ac2e587630d6e22444e88301139e1072503c5ab001e081c99749098b56172c3b186b70e6617942189097016a1074948890906462512468c16909f5136e26d88db09b6209c00785ab0d8f17249c387628c530c6473244db89b6204c26d86c70b8a097c503800f0b9e1d8c2f288af0aaa2354513862906523fec819940711a225cc847869b119a236419d8e18940f003c46b93c1115d1b1e26d800f140e1b1c26d8a130bee2e644674a138b3e003c2e787630d6e136c2f2920b0902284a363ca3d0bee154c3638a18947b173c3b185e5144f3b744674a078b42136c00785cf0ec61adc503848f1427322c8ad88c8940f235426dc4db001e16ac2e487630d6e281c84d937d1035217605f80b910b9281e35b9187140e425a508c45b2185283629a8c088c53123c72f8a0d0c52348a26dc00f09b616ac2e487630d6e426c41146298d2a0e7a26dc00f0b5617243b186b709b618a484d881a89b716ac2e487630e6643e42a986b70bca136a432d09b10c9283672f8591073e106c81b90da8c53154c7ec87610bca16ac103862918a9210e3588842941340dc61982fb23f5224684d889089b7344424084da867b130419e8504940f057c05a91c489b705f418084db20a5280693f8ade85ef0d3c17b84148b8f12242e3429f855e0a7a069c5c501a505760ae9192885716bc21540258b2a00921c9c535072527ee1438a7693d314dc65442f185e247fa4f3c48d1de126de2638abc935b01c4714499d87d23b62186c2550619266e028933e933300645f942fd891a305204bc09718ed009617e8024897f17a48434305860a12fc27249959ec6154c93f8ae29213154c87c89090602120420e48538172211a428c851086a110c429485190a210f4539498f888a)) (q (ReplayFast.packedGroup 6 0x347c81883bd008a07546518101183d096e12d869783de18ae2ad801484b718ac12d86972782271a34bc62b0b961d8c35b91a1141d18ae2d285ab15e5096e12d89a104b618ac2e593c10ec625d435b909b107518ae0f7801514e20a2c9c091050ec23f7438c91a10ab218ac34b89628c571bc421c862a8de3261492989668c5718ac9298987131a4c944c2462b92d225bc992896684b718ac12d85cb0ec61adc9e089b526fa25d212dc5c503de005468285e3220a31ac3b190290de2096c0638c008de344143b181ef0bc613542e280151a0a31ac81490bd04b205bc37893230e691bc61c580c714be3a5c2718e7e8c5707bc00a86f10ab218aa378c1ef002a4d442e587630ec23f7468287bd2052258c4d28697a4a62602315c1ef002a34142e58c6b0de21d8c85e85e30c561c3c814856503ea2d0424a873526c610c409a91470d2d1bc643785cb0ec61bc455e843f205226d2378d3c1273a26d2315c4d5045f171429d41ef83de146c9b481ef001e156c0f7800f0a46146c26a822f184a034c2ac86f0845f07bc00784d5045e156428b422f83de178c11781ef001e0eac1fec48d13a508be00784d50ab22d0c59e8c1483df1d4411785a109260ff4315901503de16ac51c41ef87fa18ac11784930b4240543a881ef097a17944e883010b961d8c35b849324761d5c1038a388c5708bc61283fd278218ac2d5896a8c5707bc1fe93c1045e18ac4be43fd845e124c2d081ef0ea20ff4144901519162adc24985530bca320c4b8862b090a15fa315c4bd0aa630742e543fd83de32b429e89ab0d5908be0f783fd0c5608bc490462b87fa07bc3158a170aa614f451b43fd956a1d4449581ef045e154c2f288cf090e2f3a117c5ab0aa6179468891a907fa27420f7c7511a2a08bc24981ef184a168480a8aab174a40541449013156e183407e8b9283df08bc2d081ef1a2908be68a822f13812ad609e8a60845f156c100822f1a2e0a2468f8751147216ac3a885cb0ec61adc55a937d14712ad636486b726422d2c0af8ab49a3f12341d591690b064f0a3eec2a70fb908be0d191d5099e01ec1174d17827a2c2c2f04d159a2a4f044614d158ab632b63a88af3118e4372579d3c112e9270688988db0b56425c35f876d110e17224d5c13d26a520de144820115e51d463a885c50ee20a343adc25d05ad1d463ad88370ea213548d08b5d138242f23a8c8370eb644143b186b70ea230944d591050ec6178c76e93de9357135426b937d25ad1d4688287630d6e1d842f18cad2342345476e896b0ea226aa68ac4d509ae4df43a892d6995b46844be483789221d6c88287630d6e211c9e0883682af055c65681a1246d323e03d8321215927ee1d5818313f616549bf40c187ce03046474b5d890a26f23adc75b051217b48c2820116ba44143b186c90d6e235486e815f0536466c0c8826726fa23923adcb5d0eb63a547f4475ba20a1d8c36486b70aae22bc86e90970eb602fc61288b696bb2d742e28ceb84ba33225aec5e3220a1d8c67586fd090a34145ae8fe89a0b0eac88b4cf587ce32b69918cac99d7155c2e288af19ea30946754cf5a20a1d8c36490dd0eb71d6c4584ceb8922442c52f825d018e30b23adc2670eb6064407d80fd19462d725cfc307173d332616b82df82460b7a268c21709a132c62478cda99531d8c3b686b70d921b844204ca5873a3ca2641d20b0ace49dc6394c7b98ce41948cd4a9b817e08942718a9a8997132c4ff456f8bc60a4c83745678ade15a42b38ede98ef42f45698c739fea159c2b991b498d74f045754acd817a4862268c4d11ad129de1f38a7694c312449ae44cd8652298219ec5b30679037610a80dc88cf13342334a718b422b32267c4cf14e127a64f491be8ebf179c3af4275842a09d23b9c5e90ee502ce4ce80b28e4312143904c5580824afa138c5ed04e109a624382689883047c8f34c3b887e2fb23eec1a31c621f723a3c2a70e8e1782618c2070412232260ec9d10ec61d84180936e982b147474088d8968722fc28e88c0941f204484d88ae912f500c89c44db89b610d498d41978422065c13e487b912e10f421c887a912f283c44b4ac18bd2179453c4a7395821db437087630d921adc5a1884114e5303e1ef9370969729f492c8b4a9817031c2f291131875301611c82529803297c7504bffa61634da233c2131c150aae15585c108cd2fce1c584b097db02fc87b91ed0b912f3e05f8ff4946f02fc7fa85e5146d2f2e05f92d126f91dd693c937c8c8f0a1c0d1877482cf059c323876697870adc7bc8f890487052411e833b04852ec67b98f7706c636fa55ecabd087e4d4211ccff304712e7e21f91329733146c638800e96f7122423c4b758a6a13f206ec5c101b9270e152839702e527064e1855313812d66246935881bb0ad406e8252841f083c9e44b5583220e745e64a4387ba4bf22dac5b5145616cc52145b58b6a16dc5bd4b4f925e10f44104b3d890a121c48f472f8a6a1cba59dc3ab20492cde28d8bdf001d2cb682590d696574d0c59b4b29803201f2591c33b14a12c762e0824d025e185a589d15d22d52c26094812b0c2d2c162e2832520ad0e3e1c78414960316a42d38b7495ef12ec283486f890e21ba575c487090a26a252ac13b01fd12a625483b893bf277421a89de9067403c5758fd0905f20cc82c882e885b) (ReplayFast.packedGroup 6 0x115a0bfc46f094d021e00d80210be217b42f5801300ce021c0c3865700a2064c0028681234a0adc0d780750cd20ae46dd817f20f606c409881230d1e43841e5908a832717bc2f6801b003e008480f93391271021e00d8067073e17c4471801b00ce0084265851b030e195c2f7858f0b0e17ac2f685f113b6441c1d091a5010e1864333901f0da608f413285190a0208043068193133d276e7ea84cb93b6006c03385f10996043427a852d20ed132e2f785f115962c6c2658ac6959714cc12384f493b7006c56385f10bda003c56589db1ad61cc2565c0fd0bde243a563c0670c711a6663a83c8827304e434c4647898a191c0424ac5898614a42dd9083247d2af635b870f15792a6e38786b71dba121c54d4ac384022ad255ec2210af23a0a55ac5330ac92a76420878a8a3b0a4428e87709533002c8d04a95891a2ee2511ca2315174efc1bc835f1b55210637086bf0da2210253ec16b02d2008a53bc2570b7a0982013c02700b9289e5138da494e74a3c141471d85161c741414a6f920e23cc148895e948b07ac8de488b91162b82022c04b008a44b251cc00b018128de6e28dcb08c63622518c353072d1d3e007874e93e327c41ad83751b3928b634d907d0771287e26281a3244a133c9478278942f12442b2851b108d283e0b18bda8fe31fc41a54a0b8b3e3f8a504c44b045927ee28583508ef70f0c3bd477f86ae4f921e6d0b5214a109c1e6877f239927de06f801700c527d60918125242903a66c18bd501d23ac40778d7a81d32f540748d6e93e33c341b48d9a93c3048c8a649df890e206a424c8491201277646a80d1125d21d62488cda90e739e46cf80e31d7520b643a8873201620b24e3c5bd0bb9270602680531b850e461a78f88848b08440938244871f0e441c747518b161d424dac40b05e20e524d5c00b0ee126962a68560931b3a6c74b83571d3126160338c13161d2606297851892fb067c23349758e6a333422c48efa602008c0b588ee92e300640b5832d00f6021476448d1899223422cac59518f23f5a4b7c5ef091a499a394c4870e5125ae0638eb71f863d9c569907f110925a62de91f692b314d42cf9243063e28346f189b7189216542c78589192647844ac4967891a30324b2c5c312e6149c63e891500964e5a3afc889018e1d7a4b1c7a520fa40ba4b0c5e30bce2e3a461c3e7091613141208a77226a4aea441c189255e0242437c319065a4aea430c55902b9216e889864c85570a24155484991f20c1c47b4843a1024cc241fc163118520e60b188109067149472847bd84262c723c1c0b910711d7e87a87051d690c3610882a3061a357a3abc52513391a260b186888d970c1c36547518b324cc237cc51f0dc91a2628f8b22886710cc34446e587b610cc7f545758a3e15d2365c33b0b6640ac38987431bfd1a5e1088c668d130f6c2d986e48adf3cdc79c8363140d132e07e8a6e886b124c1dc43f996562ed21f1c485103d0c862e082b116050c2635584f4857b17b4265425b80f60c847fd42298d8a435411641ef88ba28220eac021244503060f780150ab60302069c16316b903060f780150ab2034c060851d03de005434481d50452236412d8ba10a3a210c2b784df0edd08a624683ab13f6274a0eac1ef0182034c344851d0a46146c00a8b3314164d441148b19090a3aac0ea4229875627ec88b8b2081a707bc00a855901a507561498b8709be3fb2069c1ef0182148c26a80d3002a156c0ea851d0d1208a412d8a99174214743af8b8484b729344d08431233e3f7c56942298a3a0eac927822910b62a642f488330d961b4481d85f909be43fa114c1011a09075606081ef0a3a00542ac88d882af0a1c0d1919b0df2133c03d928f27fa4a72060c69704b6055c06081ef002a1684249828719b503060f781d501820af451c828f153a08a45c542bd83de0a3c3b8422981fa0f8a0abc0c103de075412d80150452068c2ac84cf252a172c3b686e102ae28e439890dd1596057c140c6f918f601ec947415783de4a542e587630d6e055c18490bd0b961d847ee87630e1e1adc54d9253142d08a60ea80c1061207bc77985cb0ec61b2411482bd14722b9c5f687311c0a29f2114c1ef1de60a3c98291ad236a02fc5a24157958a4df44fb40c183de00541d580c103de17140ea80150ab24a542e587630d92096c4fd83f9191e40c418082290502055c8d6859527e10fe60f7801504b607542e2855913f6279c94d8453069e09645e14281802a2b9c51c8731106640f20eac1d51342096c0f780150ab24a542e587611fba1d8c364810109220a0467e84d501a60fe421a875121ba1d5c21c83df18a213642428c828eaf052468d8a8a8ea328b452286f18976259221ad24902921dc2202c33b087210aa1fcd2950b961db437087611fba1d8c36486b703de0fe4398840524a62da43c18a94880b426c43043f98de227d20eac1ef002a156494a81ef002a096c2ac810109220a0467e85cb0ec61d843b686b70d923f7437081d507f2101492988f526be24aa202c5cb0ec23f740f7840514e627744418a1e880b101421a89df195228b2202c96117d90fe62e587610ec607bc42483f90dfa1d4441f90dd09c6136420241d583de0754378925312850a0614381a305011d4656389f109764022378ca31108227820eacac326fa27d2080c4910756))) (q (q (ReplayFast.packedGroup 6 0xf1402992e4822304ac084cf59004e3d4c1ab83c5000e3bf404c80d71d1a3d741e781090e0e3b9c867830f02a5027e18786d2811f009c7a9835506ae1a6c7aa4007804e3d4c0d680311eb2023c6d9804d012a001c31a813b013e04447aa82f50d360e147af81211d8a049408f81231eba3b9c7f78f51078e468c7b682970a9a03fc1e6c45f075d044601880271ea6023c6d980070c7e1c2404a80270efe3d4a04fc0d71d1a027c52b408f88461a02013c1ad01ae3a3401883b31c7e107c7aa8f59011e044477e86951b6628a4013863502423b141e6867e835b102c71f908f09c206b47ae44e189c23b9c06b8e8d0212049477e4219802e0864660807c89c313840958f5c89c3102c71f8f591eb60f1c06b8e8d07663d4c1b584e1079e1c1c8608ed50c3513867ac8099088f047c77e440b81ae3a34087840b1dcd108e06b8ac71d1906b67ad80d71d1a36cc0148031035a3d6220fc37f0d35102e06b8e8d023e199a1e8c0d70c310e0e0888e3e861f109c30d42ed8d5613da171c0d71d1a049409586571df90b8634d8c028283001c603877a80c300c41aa83831b66025403083b30ca1042e04c803100c31c1c875806081af035c06340a18a6602848c088ad0ac103de90f811481af035c7aa810b05da03dc1a5410b828236cc7ac80f701ae3d547a98031000e18fc384877b0215050607b90da81af035c7ad8f5906be03dc0a0890c81ef035c7ad8f5901ee0c747a982e31eaa050417042e380620e246d980070c7e1c243bd8f570a164e9a170c0d7063a3d4c07b83551eb63d641f9803105c63d541c48db3000e0b8431d42e3863a3d4c1aa80d71eb63d641f9803102a61bdc170c71f088d03de06b80f701ae0c7435881b509261bec1dc41b5a74e493a0d6c3c71435050620f84231eba04bc76240d79eb20fcc209840b1ea6050433480d700623344669802d000e18dc37482e306160c3c7aa82e105ca0e147ab8f5f274e1384791850f0a2639320a0cf5908263d4c06b83f30062436c6d9802d000e18dc37482e306163d54172810b8d363d5a06bc35706de3d5406b8db280633d640d68031211e05047aa810b1dfa048476281251eba109c6d98a2914b2038c74680c7089624320d6c031211e042c77e81211d8a048c09f80311b66038c74682d721090506018908f006236cc0da83d11d1a05045fc8a590d3606b20a0c10b1dfa0484018810b1dfa0f447469085036236cc0da8f53005a02540268a59024a0e147ae8f5f078e047c0918ee71ea201c40a087cb1e9d05060e78f6d028106b602081ad07710f460858efd07a236ca0dac10b1dfa06d474683d181c6295a0dac1211ac22962018c3d1036a3b140188f531b6629640718d611d190f460188c8d1ea506d608581211df900ee05192de806300c41aa836f00d636ca018ce3f007606d40858efd0f12023c32781b107a200c2327c10b1dfa080c1698cd11b66334c08f81211dce29640878e8d1ab218120dac03b1b663d3c71f864f0c8a1c043b38f69036206d47918f4d029a38dc0d48f570a7a1bca327c64f1b6500ee71f806300763a340858efd158f043c08f8ee694af048476249398cc603e23c4c3c70cff04947ae410b821636cc33f8ec501c24314746467f824e19fc369cee702123a32340d08f1c7d19fe0858669a18a36ca085c055026a350c3348e3f024e042a334c055026a03b47468bf91a85199e0888efc8caf04247734651a7323d5a327d0eb1dad042e0858ee68c37049c762461982223a320fbc15f1731051e9218964826716ec2ec4051817e02e443540138172206a008c58f244a00444db84f7205e0c7ca0280670bde17b41d78005028e42bc1cf40118bf6004c00884f324d900462f885ed00264454083809d0bfa17bc2c784fb063e0c6460986390022079c8ef91a4802317c42f691150cae01441d981cf000a1a0434386690786026c0f591e5026219fc008868e802717f4009856303bd004e2fd84f30bde17b4009801f0c35004e279858f0bfa29f452b911903ee004c16d82a9158d004e279911903ee17ec083809d0b1e17c41dc839d05ea24e4009812d0c9e18e433386690c32194415d87888027041c88c8acb0be2163c2f58133056e089c009864f9bc600e2009c107013a004c36986390cce19a4347864f14ce32540f490e6959717bc2f584a6927317ec8e984b5204204bc09886d30cd218649d989390d0e194464a83c5012e41820fbc107013a004c0918125024200140fb82f5211e19a434793b312721a1c53390b701b24182563cde3010d295e27985fb0781289e9af86b52092438c6268b5518bd276e1ee80bf2495267e246907492d70a1450548e7817a4ac46794861a24a0304444482d91c2030452b475f8a1a4202306c0bf15f1161e4fd83448a3311441cc44cb8b4e4aa461f43a180322fa21bbca2706ee0da41b08d9e86ef3c541bd8d9c8547117c25340d588ba035201fcd2b0a9a357c08185590546423c031803f07750a8e15182851a56357c08f82db0ac6084409581a50312049c129857d04ca4f6c18685ed1fc60ddc8c28301151a031c0cc845711ce1d7c074860f10590dde1428d2b034a0624132855b061a17b48c2819908ae239c3af837710c20d44501896a84cb4f6c6af82a3050a0994993856323e5012e02583ba84cb1534695423d9c4e254a0c9c45b26ee) (ReplayFast.packedGroup 6 0x16361db8db88a970e9461d89208a87171412e936905ae21e42938535051a150c51a8b21114216ac22286c68a8720842d3853511aa244422285c90ec21b044ee92a28557095415540d78a5a035c63e44e189c2302206ec0dd20d507fe0ff8da68a53167c80a4513936e23ba287c5bd18b5142e74d85d71d5d142649083a515991386299831f248604ea064cea90192395a24fd353093e047c0918b7f22ed131e78c8f1306ba3692255c20913d512660e0811c88eb34a442b444982b20eba223c44b104110ce2629376884712948b8441fa40214e453b85de826714a4099432184c20c82205c03f01810ff67fd908f09510fee2db89da87a321042fc43cf817e30aa1d1d14104b90e262c58599108508de11b80de80a30144442833b279d0bee0708d7e85eb2fb443542e5a49a13da050c2f514c202841728c7d0ac10b9617a80a105ca2a9c56a42e585f612440ee82e485f71244050859f156e181456a801105cb4464172856485eb167c17a82fb09e612447fd89d90c0a004417242fb8706159425784ad05ea167c1c48203163e446417d83c08713075c00890748707049439a42fb82464eba17ac2f518da163c2998cf1095e162425685650b3e2c7c97c8c7d01420bea19fc15905150c3e2d685b317010c2e26384fa85f71de42b042f585ea158c27b8c7d0b12028409289350ac10be60c68ff319710bd663e82f51c22128c09186170b1225d217ac5610143124454280a105ea15942628de3065248b217ac59f0922336c26282f509f50286050855b05f5028605084910bda167c5fe820281430be4262859f0922336c05081db223213ec196807c81430be42cf84910bda4d7417d820317ca028217dc56310e102869b184c51ff60ca46f191d30142116217cc4c505f233346f185650a6611648e942f98aca167c2488cdb09e60bd64ec8ffa85c703f45134297895e12ac39a428386520c7429d427192ae24dc19d891882b30a5c246815902de09c417a848d0bde056414b816f20ea0a0c61984f3188a1592141c2f9091a17bc0ac829702de41d42cf910b04e241ec72182fb0a660b8c813828285f7409c098871c85f30a5c0ac816f04e241ec88b82f91c86003217cc29702b212340b7827109422162172c4f321420f02141c2af197105660ac8271091a0a5c14182e505eb00344e942e588ea0ff2171c01512950a0e2468159050621641718c7d091a167c885801510b20b944ab8a0d199a13ec18088dd12b6246449485e50982081c2438433126d0b9663682e382624702141c48d052e0a0c4e942b1a4d20982141c15905060cb431485ef0b3e31f414b800d1c860bec2b08211056217042a58a7285070564314848d0bde41d461984fb001a390c15791c0842f22bc0b188d682b7231c4aa4159891a056417282e30bde00341d38e4302b6442c17d829709421264098812f024a080c65c8283002a16342cb8217227615942b0852d04b208f417a90d30d190bd634293e3143a1a32174c83910450b960818ca282b718042c2901682b30b9430082e30756056c00682fb02b20a5c2f781a91e56184428442e58bde123417183ab0c0a161471e800c838b121c5f6415b88ea00320acc29705c60eac0d4815b02b2003417d82e509420712172c5ef0c2a184413e86010b35071614b82e307560e9c00682fb092a06a40ac801d0032478c1ce81910bde15942b081c5026238f40978e4f0c024f3479580150b4616ec4e6925b25560e943aa8abf0e8a2edc2a08bae838b07d40ad8159052e478c0c88297092a00642468e3d026204bc03e8285279a48fc1e080150b4616ec4cc89cd038a18243c28ba30e92150a0e2c9d7038a2eba171c48d13a60a5e9158287091a17bc30282870b0a38f20e7c1991d3906b62258a3d04590516020926482831144526413ba1da335496082f9146104462d3872d0a0d042e049814500561972084ceab235d035e4db8ac4813f162497c409784aa01862de90c880bb0a444d54035824e04bc95c8478806323144ad88f3047a4cea014caf11ef5001e01880351b6601841aa80d71d1a00a47ac809500ba18fc38480070ca101867ac80071eae01847a980351b6600c40a04061a23e018201ac06119ca025c7ad8f5900c2001c7ab80d71d1a00c47a9803505ca0dac1fd830b0dce1bb4371871f0de614f404f83891ebe003c224409f800e391204bcd3300c3018477e81211eaa018477e8ec5012e109c33f4097800e3d5c7aa80970cb21bfc1d182e31eba118c7738061088d026630a8560812f3b1406b8e8d00624cda030c0971ea6018404c911f00c20f4471f8f55013e00e4514409f800e04247ab40999eb202640038f570e0e3ffa04bc06107a238fc7ac80071eae00c40a086ee80c3025c7ac8099000e3d5c1e580d71d1a00c41aa809f1eaa01847a9803505ca05041e78db30e0e0e1c375938b1eb5018604f8f5507a238fc0308f58813f0d540038f5705d2025c7ac809907960f3c383809f219e0cfa084d0cf271a027e04b80d7013d025e1718f5c811f1ddc04b86a8804f2c5c253400781ae3a340038efd07063d640038efd02123d741e380271eaa02640d6808f0d360f3c1c3810b1b6504260038efd01ae3a340958656804f001c77e8f59004e3d4c0888ee700e204ec08481311ea23db40f68f4f0a9a073c59481a882a715340d5413b86ae)) (q (ReplayFast.packedGroup 6 0xecc23e46118922193c31b8611096918de32785b90b8209742be8a0906aa12442f5865d1fc618dc3088bf31ff627644308d711d3639fc8a28e9e8cbb193c2be849f0bd63f8c2b2855b05a62cd2327c4910c9d195e2ad86ac8c9f128c49a935c8c6f423c6468ffa8bd320d409b89888aeb0c1c47345678bf225ec35f93e08a3b43fc4754483936e07521f1cc2506522f7c00a43dd8aae1a221c1c5bb25e10aae00585ca83ef16ac81d8765230e07dc2e542398eae0ca4224843483e3154c3a74155851200448c240bb8176004a082c15510560414410849f07c505560198105090214dc41182390706385431b88270092209428f8821089a1cd4423849518dd00ce08289df006610c441481f11056326c3b187330ec2169408285f70a6e208c22380490a46055441384bd21f20c049b783e302b220520aac1f102aa20aa0f8c03303e2111c155849f08b500ce41481050bee14dc4118033104a444418083dd0473277c08240339052041429b88230472209c0078033105616944e8830113be0f7608286b107c500ce29b88231052003c41381f100660aae1f1810483e307c4082423982aa157c41541f190360e94241865682ab20a429b8823147204144148155103633d41f14155820a0fcc4ef410582aa041441485371046030400593c1102208e440a85f1050e461440d8aaf018e071455c8c9903e108e608288290a6e208c060800b02aa17a410482390ace482c8288301086202d48b18aae8473205c29b88230aa6209c2ac855b104a1474415410582aa205c29b88230b3a208424881051056178c11c8c8b102a21042fc8553104e15644128575103908e6082882b0bc6208429b882310220ba42ab8ced196e1c2c409851b207616f47358aaf04490416410849f103e12442dc859d0472322c40a81051036113425184b0847314dc0b782e91042124440e85b910461574900882506a201248008a8b0d96288c226881a82ab14dc411865d105208e441585eb0b720f744088289055625bc8c28813103e206c0aa81050aa620543ee882682ab179c0aa43dd8cba20a411c882b0b720f7440a81b1054f0a9c14292850ab604ac81f43dd8a6e208c0b18557097d08e62f1865d105214dc411823910220ba42ab85f90d7e0f748dd881287bb0c3432742398bc61974414853710460a244b7881f0cce209c2a984bd0e160f74409830d102a08e440e43dd8ee6320440a83dd0be2461440d46678cba20a414485ed2826208232ec53710460304005865d1056178c88290bd23421d8c2a988111536209c1448a711035197629b88230182156c41385530bd6002c4d78c73102235f4557464f897e205229bc0a11041146629b8c0921da146231bc6a3089a20821c1c821103a38540248559104a0cec2d9865d1046193c22683830c6d19762998659898a2cc232bc49f103d194691e84e08aeb15d4327c9df0c77113443345758aea0cec0a080488aeb178c2d98637024a2aa439a893f009210c440d86f90aea0c1c41385572082204424b8101103d18de24892ef096e4d8c0248431089a1254707881a8c5314cc7314619846e49a2123c237048e11520b6c8d902da2492123c44f0a663cb44b1824700921864194813f0dae131e4f884c68c3308dc30c461b97ca08fa2dac5330b69186629984550b6b2eb473193690a93312488e4519a5e61462270c557141d0c562d48a46861f0c540ea42378a6e1382056c0ad046d0bbe2d3830e807b00f42da42398bce237a0e0c487179506fe11a823882f300fc1774105817e0f7407e879f254a3042024c9111032186448d817911ee012468788cc809306fc485848f051e11340bc88f7026e186448d859d0b7a176405c8d2d11c608440e08cf90d620f9c1208525060201242768913020a322c6fd875d122d070630c891b02f223dc14781bf121602e409b8d2d11c60844486848f0b3a243c2428497198a03ec0e08c8b116a155c31b41c18c32246c0bc88f7017204dc69688e326a22134853828d038204720dfc1bf121907060e08628837f02ec243817911ee04dc30c891b26a2435c2a487170dc219ec99582c121d20afc216811d11c6233414680fb037e186a314d14d116905e614781791216121c48688192162408c466830d11c505e63148179051d18a652689108c37454445a428f851e246448886191236186c48889190c52002c06086378142244a314c9190c32246c882876311ee24449a88ca911c617c414380a112262a6c72f890a8c3722d4050891315320302147c919051e002c00788cd0182156448980a1166e2e64194815f212605f2147c28f1236186630c8172851f0a3c489861981422442147c919220a1d8c9e088b50402244426a8565142e14ec2ac8916839700ac9748a448307002c88240d78c32138406b85430c32095c980818b0306252c8c085db0b1231b4817856102be287c47582b7051e43fc35a8a8d1fba00a451a8ba124a62b820c1c015098a31c40af8a1f11d643fc35a90e30306156c2a8828f1c8d060e00a8c7117be287c47584c503060c046f1832907562484171932d0339060e1029305050e068c0c181cb0766078a30cc5430a3614cc293861912960054042815f21ba28d42d385cb0ec61adc10f8a1f2609186629a85330a3613b4279894b122233342a545dfa30a24822a1d3690a66150c4a5458f89e6) (q (ReplayFast.packedGroup 6 0x1c403a806f0ffa0f7c39081370f39027621e807100ea02743ff84e10ce6412467087f889c3027408387e900e201bc21e87ff090a0464237c1370f2d027621e87af0f720274083807100ea11bca09828709c21f9c367872519c111be242807100de11bc393867b0913046409b810488df1ee40388075189a33842348495127e1fb221ec43d093e11bc281809d00e201bc475828709121af433c83c90bbd12262889096887b10f4244446f887a11bc244c80b0a0610f43f182870f720274244446f8a061ee42ce849f11d61f441438c8b246611bc5b64503887a1ee42818515101633e405a82dc8a2b0b74288c49f01721e5a281c07100de144424f85031241144621e807100de1fdc281c699240912262448bb8887b10f408087b0887b1edc281843d0bc61ee4038806f240a14443ef8553196a1f5c31d88ea8a2310f428192050a21140e21e807500e61b3436787450cf2315c56e87b50a061f7c288c0a111d5140e3dc85bb00e201bc1e485030fe614b473588068a071ee403880732756057c5ca44e1820e10da21ec2870f72027454a4437a40a1f5208dc4511509041e3d887b90236027421b84e100e201bc3c7843d0f810276083809c89c31244933443d965a0f2208dc7b10f72022c226843700e201bc3c987bf01720b743eb85f1061a1f3408d848124cd10de045844d00e201bc03981b1086e1e4c06380b90002071c16e90d30fe61f5c31c896a886f022c218842e87fb1e6c1fe8798885f121c206867720761c4405f9210881b01c403783c887fb01bc0398c570d3a3ae216ecccb24090a762b182dc84f30f243d542338182002c9e042299d223b1c0718dbc842f2c4c43941f98ade281c1b78a6a835b2224739414f957622920a6c0c1081904ce8b1831d00d903466168c2f0c0903360a7814d04f1022e21e905d020a08cc045843b009227a436a85191a0208a40d688d5040e24ec4a389450172425c2f383df097627f2045c23302660a2404591850b221a2c87e90da811708cc82e842f046604cc1448105087a022c06884e0811708cc082905d0172396406680e91cf6423c00089dd01161452066c0cd20ba08cc08280b919ce234c09981b1057204d416582d520da3a8c74981ed053a457c35781f8826708cc082843d20ba085c21784370172144409989e911b201241fe8b76886f417421e8233042e10bc08280d1086d13866319184886f02e472c442fa5722f1a10bc233020a10f482e910907421d4c861821701a23b0c4f693e3026a123c25b4217a0ba08cc1d08753218602d445788d7042e155c11286bb0e6e10bc36a88d909c2349c180851b218a0e6a217c0cd20ba02d4082823322120e843a990c3042e089435d8737115e235c2ab804921b64b0c77d88d905a216ec2ec851b233229c446d4233846610f4082905d11aa0e9485889208467417421e8233085e031c08280bb187a12449338437090e435c811871711921afc14282251416085a21bc10501a242c472c8035167910be08280bb018e242446789ed1cb204d409793608467041405d80c7087a41742ce843b086e012448488cf25e6425c2db8207124a1ad43608233209a0a34217892b053232ec472442f919e0414484849f242a247c1ef87190b6e1254097842f1836140c80445198b6616dc46c451182de396474384a181a2085a21ec0cd020a144448e892f09421104486843d25b112864978491094224c428880c7020a247405e8c3d24ce05bc45c81631d0d12864978511018e041448e80bd09221464250451189262a1449744a1820a0124220905d200248bc6bb8c31033a0dbc7574443a13a465a21ec2d524610ff61a7907d22850fae03690db083903367fc853907fa0fac2ee858b0092041421e844108762474066892e887b3a7486d8d4c87fb4b3c7fc85391826012483e89b087d7177405a858b178e004e05f801287d302e49f6422b8c060a2409f834104561134542434190660d2a115c289027e0284144822b00d60984191c23f00910a0e091914884574ea4086c289027e047c08684a123cd07f653b8e6a821b18c42fe8289027e0a1c2d081db0242048c09281fd1f4e21143ab807b00d60d2c1d7822b06524b24204810d269627fc1418564821b00540868bb1047e238457f853a84570a24601813e83fb0a2449f813e8277021c99940d387d60fa453e90c28153003c1a080a901a604ec4cb8431128a430c0af9291045602d43a6413b814202a41a0832503f9034e054834101a6251494883230862430c29585350275034e05483fd01a502a61a080a921e2263c0fec9a103f90ff60448340815302a45a742e7850e48cc0958b6c81530d0417380a90862003c7448301019a0fa41d78c0286830b9c054800f10fe221c2f383410a22154c88783fd0b52110c48e43fda21e15b42d48e6910f90d062e280a103310b9e21882e70862003c2e283fd1a02273c24f834087fb123421885c50332225424f89ef087a144418f924307f910f62f280a903e10d0621883e70d6234049dd830103fa21ec909832485cf221c4c78d0103fb041421e890c81a7028458240a986820e942408431001e193c17385a90872428c362831d045a02a405a85cb236a1d8c10486b711d608940af83c12186315427581fd01a5193e21885c5139e34041d2424ba20623aa021c3290496010a31bc3e719ba) (ReplayFast.packedGroup 6 0x247c40f902311d1055e2dc8c5b27220e945c18b631242226428490b102ae058c51788eb05ce26f20e0c0a1162a08dc0508b888307060c2e2828e8307060c0fc81c11706030442582331175070605081730142156c044c6110112031a0c1c1c1030605cc0e189a1249e068c475855b01520ebc6b280b51339070e47482090346247c05f9090838317142ad8321002906b6060893c8347156c007418383f201220abd02316c5054e2dc86170f7a062459741458142116a08cc0bd157904462a683ba820f115c0e740f7a60a087a059cf9b0a023e2a055c92511b2290c0e040a58b7a0f8204ecde3010b028494d407584c201ba039c49f033101c6086936280df031c09f814f03590036223822c80070b2c09f4001801a00043b18279055616a43d640018002057c001814502ae0272000c06f0002000c35b809d001a287c06081c28003000435b800d1fa60aaa037c001001a01bc36486b7240a01c2037c06f0555000e00180f680e3461c3e4406f8d6e3f4a001c0010d920274006807100e601bc3e28233100e131403a8119055615ac2d1856d0006230c13587d880eb0004037800d0f8a08cc40380750f6a169c15585cb0a360f8a03ac00100de00343e282331e5a201a037c09d00de01d42ac87b480eb028400685a70b9614844d0891280df027400680c103060aac2ad85a90ff900060a2810701ee0004037832902dd01be07b86b70002057c11280b5043e15e466e87af00071c8c03880751911000607b8493013a041c35b80010656021491d80a507561c8c34f807100ea01bc0398002814b124c35b832b24761c8c34f807100ea01bc03983bf00823374001c0031d7232243e1400380e201d46448800800303dc04e800107520c5c21a400181ee041c04e807500de000c05980a50156000410e854d1c7502ae249809d016606941eb807100ea02ac1d98e67043a3b92052c0b3210a02740d28023014a15344d640b3840e15dc04e811100fa387c05283d30046333405981a3001904461038577092600348e2811102a60ecc1eb80b3034703043e9415380ea01cc792821d1d1d044603780731c72087400040b3801a002c04e84d108ce05dc08887b48007003407b87611fba1da43a187230d921adc04e8221016a47140018fd7034a13440bb80b30016119c3da85a715ee156c1fe40b3813a054c00680c10fa6494c2ad880e800703dc35b8221016a471408381c700fa000a055c0ab0139000e04e807100de000c71080ab84e629c2001c09d034a008c35b8153001a088405a81a30b4217b415c85c5015602cc4d6854f0006097a055c09d034a008c35b81a30b4209cc13b80ab05020af41328c048503054c15c800d0b8a097a132c00d0e461b2400585c107fa4f043d041c7820e01f4039806f1c82054c15c913d0019068e2cc8205044202d44ce8661251d041e0a9876d0dc21adc04e81a3099e0a0404e82870346057c10f82050c5d03de0e387aa813b0994006800f01ee027462b40f79012041c3b180f6820f1c8c364849104ca0034007807100ea041c9e081590f8e200c6458c4d0b421fd2132c265101a02844044265801a003c132809d8e961d9404e4265801a054c15c801504ca0b743da83c90ad215dc15587630d6e1b2439183fd18fe31f21fec15300e201d4039880f26321f7c0ac880119c21fea1e4c07500e6151a132c2650aba1ed407b87630e92028440482dd80ea01cc56e42658aba1ed407b87630e9201d40398add1019054e0a9800d04ca09e613c80a10f6109e600680c10f6509960c187bb001a002c0a9855b0aba02a488087b483f3378c262872e82a7054c3d441c78cea10320e1d1870fa5054e0a98763050a17c433a807100de461413c41a984ca08042b28527109615820a9c7a70ec61b2490241458d9248143d341198d92481435b867500e201bc3e491870792057c66687d6820f48143f040f7801a003c04ec0a90b9d003600681070f510036006809d0f41003600681370f1900363dc807100de003408c81150f62121424380b50f5e33e43d5400d8cee40ec00687a321361e32006c00d02be1ee42de809d020e01cc07b8533014233bc63684fd0bb204fc2648d61035214dc36b80b91ce103de00681630f650036038806f038600342ac83fd026e02e407b400d813a05bc038807500de01cc0a28e391c76386c0a9854d025600320a2c09d02de1ee42de807100ea07e40e38ee5028a047c73b878c838f027486981c683f31ee404e81072402316c8219085027e10c42178e770f25071e0378073076633dc0fc8791122602e40e341c383861ee40fa8ab483871ee4038806f00e6070c35086a5207619e411283c9016a02843148920813b027421e87ff020e02743f4809d00e201d403787f907be11bc390409d887a027416e8485090e1fba16ec7b9013a120422684b1092a10f42ce82dd191612143ec42dd8f7201c403a920505ba1b3c05a87251c120f64236846a813b1ee421e859d00e201d404e848f089a322c2588495086e1c9c23487d905ba11ae05c8794886f02743dc859d091e322c083867b0da210dc038806f09110276038807509c219dc339903b2092438c235809d087a1fbc90280bf0fb2425c3c087ce89c31384083807100de0f243f244e180e201bc08c840d026e1e4a235cc4d08d60f7c3f6409d813a041c3f5843d100a))))) (q (q (q (ReplayFast.packedGroup 6 0x15940ed84a50c61027600890d880df0bd403740858022165c27b90d9010a157400880992602165c0c4800905ca13dc0aa80a1025e43b404e80a725762cbc9a682b0814f165c050801504ae086c17a8829014e064c078409d80224c042ae818902aa0374965906b002a0964053812504ed021605084a70b26267a004c02f0022055407b84f7205e0514004809d122a16ec2e1801502be2374483876f12bd01be12c845325363c2c4ab400980224c040c480112602061c00884f7205e17c498081550142167c10885c3010a066c18d84710162002485792d300dd051607b8de282230a9402440f7898602762b0802f805e165c2c4809d01af0acc30b409d850e38f2017c15505ce005415980a1005e054430b402f850e004417284f70256120c949401181ae027401784f30022074c0884011813a00442cf8bcd0ac618141da81e281af00bc279860303ba0f0206ac5c10819027606a80a1005e057c04e82ab0ec61adc28e809d01aa0aac3b186b7002200bc0af85350a660554050828702b20b9c10880a90d56051406b826908a5035e25380d7044a02d413082c9262d035e1308f9681ab027400885350a66055405080d5050e0564173821104d24a6c22984a70e0a05140a78f2081ab0284475853302aa02845728533005e057c87f86b50412149c4ab809d09e613bc0b4816b0a6a02842cf8ba3098203dc49b80d50b66035c9b883df171103de2d6916e81af279ca0092bb04ca170492340d58862133494d409d8a660554017815f0142027406a8015029e23741038907268e23ca06ac0d502aa149c06b802e81ab00bc04e80d50142057c28d85a70b961d8c35b80f681ab00bc2799031013a14cc0af8535014225040b380d5040e12aa0b3c0a102aa149c299802f04b2053c27984ef0a6a124c09f83e3164a4d3c55840d590d2088c494409d850e14cc0aa80110142167c50f8015150201d2017c02f0c8e027446880d505ce11a40d440d58a4e00bc3238560813b0ca4063802f065a0c649478c13065213b429981550a6a02840a28261013a117406a82c9017e22020a2c11f13c100be2938145005e15840b383bd0756158c31e41678c06158c0f341458a6a149c0a284fb0f4a051429a80390a66028421e41458a6a00e4299852702aa028422d907d086d050e7ba8f771ee202bc6df402f85ae11a429a81b109aa14cc0aa82d704b2051486180a12536149c0c68e4b005e07843018c13078100be79a8007028600bc0b38dc888d314cc0a2853502aa0964293803908cf0d444d88048828b14d4299814485af14d429980a108b614d416b8603200214d429383510a66055421bc04904c226c216cc4a515490b5e29a90c30b82149c1a880110b3e413c2ad81e102f6077c0f28bd705b10786609803923d506a62b181e082ab167c14480110c0a10dc9b48535035225c40aa80a10552019c2c782d7200a161c024443d88b60b6221bd3690a6633aa21ac0391b71035e06b80a11469035e06b80a115c1035e0af91870d6a3f7405080d70ab6494c5d040d78142005406b8956885f212c02343ff84ae4aca12fc16304bd0c262a98e7485f7028422a42f58a66460417a8ac304ad0bd64ac80490aba011c065855b01420d544b191ab2536114c1aa825d1f323e240078270808f011c05080cb0c31011e184804685b30d14024404785b2146c2e080a112b225941a880cb25360e942f5859f056a2a942528125025e220c12991d10b2e0f8c1ff84f3008e0d1417d80e905e90ffe2cb886f09f50b662e083ff05b2103615a914f15490a7e14f8b6c87ff3dbc2ae818886130284065895908a5091e050824685f70d1448c42f1842e0df41bb837b06c20bec6b941518b72252a065c3290195051e71a8d631c5a034e1b380488197028406986b103f2032c299845a8197167c0698cdd07ce2cc427e8589008f011c06540d38ab61cac81940cb8bd60542042c3090be2167c26185c30422166c042814707fe1652042d24312ca021418485f10b3e130c2e182110b36490c1559225050e0ffc92380a112e60b9c17880d301950ffe0b4897c81a7002c2a540cb894e171422983a5121a280c5938eb501961832042d2430b8a02149218431061217c42cf84c30b8608442cd80d312c90c26865830887fb12440088b508613051c63e816909864894184924305561d8c35b90ff09b6167c2e1870f0016171410f82250af2081492393f90aba02842938973207a114c25383011f9a0ffc9864309a486259415587630d6e130c666815f0b3e170c0b48595061217ec92b859a8613130c666816902be490c15587630d6e002c2ca83fd0a4e0c221fec4c30b3e170c18d859b0b320814872841a87c71aac03684fa85570f8c00585cf0556169c2d49105015215645be43e38556169c2d4855d12650f862ad80a887bb23cc47682331161023e2cf8bfe8003000404740d9800203621e9c00113350f260009062877f000432943178002196a16ec0010c410af60008624851f000430f42818002422213cc001211509de325882884d3167c5404223817e42fc1114265970209a45b0425f8aae32da099d0db026508b62d983dc839f04a40959214838f175c44841af93ea29820bdc17b255e06ba0e0c4410ae9060e226808a82af250c0c181c102e6055c29c894082af250c0c181c102e6055c4a041c3925a) (ReplayFast.packedGroup 6 0x3574630812d078e049c698861708f207b438280370c4d036605d809b27ce01340f38355009e17fc2ce85a108ae12d40908c4f189631746328261078e0b2c1ea8c530e0607b406c409b817615940f38355009e07845e88be717de2efc5f5809b078e0e145f08053025a0f545ec870303da0c5a0f3c1e101a302ec2b2859d0b4227ec06880490b3a168422c8ad6815f02ec6838bd1015e340a027c1e10176159428d804f0b3a079a027c0bb0aca167c0f781d5178205bc0d8875f009e355c5f78d0d1a8e338c0f58363078a07ea027c04f084e02ec6a08cff19b2026c1e381eb050107be0f081ef019e02ec2b2851b0bfe167c2ce81fd0a760d54107822312ae16cc25d822f0ab6256c423873f15ee141419e84271aae343466381eb02c607ea117c59d019e07f44ab80bb0aca167c29d85ff0c02257c1178d5d198e0e2c11e83b9134a077a117c5e30b6616842ce892907b602ec2b2851b084e125c63489410412056447942238176159428d80cf03fa083c2d08173184e17243b487430446249449584bb1942109c28242238176159428d85a102e6033c0fe8c270b921d8c38790d70209083e2cf859d0b42254c491894f160205cc2e489550ec61da46508743084e1414082857722c107f605d85650a36167c2ce85a10ab21574297850d009207f44a981c5124507f62ce85a103fa24a44ad84870dc907f62be85850b420304129828d253224ac18a895c83df16740f080bb0aca146c0f3c5a1126e071448e409b81764f9c04d8bd083c317fc21884b10b3a16840cc403784660a02016c02d17ba00dc5e440d188b22faa016c02d005632f205dc0bb03c22aca05dc0d10b42031c2ff810501762eec0eed08f191a0f02068c1e7020a168406385ff0c0216740ee8c2101a2039c12e823b183107762cf859d0b42218407180ed03ba325a0f3c10500aa1684063859d03de079c22b8199194e03b461c41ef8afa16142ce864b074609820f3c5ff025e12d20f0c57d0b0a0b541668121049a07820f1c59f0b0a18042ce8d131a4a38f441641e18bfe167c300859d0b42031c43080d083bb08ec62141d9905a344a0e9c1fd1a7d071e05c9128836f121c1e741ab943e02720c5c84115c5029e4c18afb014d05ce0b9818b124106a6490935f11d5066e21f8b4c82e705cc1f0800b0389064e8e782bc83171de40b941878ab616e42e081930b7e255c0c5814d02a2127c5c8861d030e168c2be84910336322c52780bf0352492c46d89eb0aa640620d4ca3f16f20fec5c6419b82a2127c3564193806a00520c5c0a102a1061e0a880a10b7224a42e080c1124505460a885c102e700d4315414d897613045d54051838e0a9201ac03502aa0142044c5e7272501a688682aa80a300d4050855b001e02a401a80cb00a100d62ad8069006a0224155884b028b1d8c35b813c811301a42ae800f006a030435381451bce4f8c0444145818217140a688610b921d8c35b9282827b4f8c28e4089801e02a42e487630d6e01ca034c08900d100d63a3803510da157c57e4035806a1d1c2ad80a91cc2003c142860700d20d540ab85e70bd6047c09590f526c6461406084eb028a284a034c069094601a409e936300d301a40b4c0c1128901a67f381690b8a061c00d81730eae01a40f7418782e605a42ae8fe70b8a0d340c3806d08b60bca0c3c17302d215741a685c51fce116c307416b80d608fa0b4c55d045d059e84d89e481ef17ac44b83ae806b129401a4073a1fe05f44f240358ab600d424690150afa45c201ac48d01ee056487a80c1006a16c4007849f23ce11e40548073028b003c26b8775069103de2ae90f502b2030401a849f01f602a4353848d001e17243b186c901ee135c86e81c50e62081c9a08349016a003448981450aaa06e41358a9e828b0c9c4e540f7801e02a435385c90ec61d2436485b100e611dc5198b97152e0e7410789c90a7d01ce1f383a50ef901460e28920806b03dc24f85c508ae03dc01a815f093e167c2e285eb091a4054827807322162cec0078c0b21e6003c1d28a5f0c46444a01ac145065a17ac2cf904f091a405401a858b008e014403e82c70c2e11cc8e440518bd6167c82780350b160144156816a80a30b140b34035828a03dc24f85c5063e117419680c7091a01cc2f5859f209e447c0b485bf0b8200d40c382cf05a6019c136810700a23e220c3c5c50b3e03dc2f5904f091a01cc0a2849f063e11740b486130b820cb488580c7202a05ac168807d030e06dc52f8106830f259c0d5416b8b8a4cd20b4c0f7093e17140a2831f08ba167c2f5904f018e01cc0b382c7025230a41d98e2c82cf129430b414581ee1714039849f09f616240a282ad0c2e04bc0b3842f227d059e27d84c30992031c2e2934b03163b3c1f48106828b127c22b40f7891614a406540f18bde167c19f904e813f08dc07885b5013d03c604f82fb0115037608280b185e2012204fc533013e16f412385d8813f14cc058809f205d02c629980a1063e0ca41ff40a79d5235cc1bd8eac813b055400a80858142252a037c06f013a02842cf9169094d01be2ae801100124c040c4809d242e02140aa84a501aa494400a80a7016201bc27883ba80df004498081890bd60554050859f205e2a340a8859b0b2a07e403740b1802207642b240a7a60213f41db912c813b004404e8c7d0ac2)) (q (ReplayFast.packedGroup 6 0x123c0398057018203e464d87630ec21adc3648719026a461c0ba910b01023af424b8474810326e40408a8282eb01cc64d876302cf022402b41578002442a09ac6b701820004247910b10a64a0a08ac0c124e6045442980c100e6015c939803501b21d8438c889f17363af45b54115a33e03045194073818200d4039927301b21d8c35b81152206467c0ac89e4822b0f9c24580b5082e1714039845a81b3326c5fd40738182056406c87630d6e4a0c05a80c102b203643b186b702ae00d4039885305320452039c15901b21d8c060807302ce03ec09a40d98182012419280351de603642e441678d6e1b249bd815782ce041209ac3e709162dec31b81251c4501ce00083e7091603040ac8049064a17bc01a807316f618dc09282c30d0901ce77980fb0b9a1d8c35b86c900e64dec10e8aa1020a27940d98a82822f10e451240ff94824d0445540f982d2030401a80f9001e03fc52082070b5646d408ac0b9115503fe07c800f01fe026439840ff800203e41448ab700ae124480981090182003c4f280fd0c7246340af843481f30004144887481b7425c50c40d98b8a0124290800f0ab2251c050815c8177146c638815f009202842ad80bb0a42241c4af814f0c5a23ca05dc51b18e2057c4ab800b02fa2362057c131025211e2049c891009102060dc826680b30c1c0244057820a016402b80491276268c4d0891e80b3015c024893b00b2024c20f40598002015c0ab893b01262b6c09b80b91a5a2a4c2488c8b01022e3402b81570bc6012449d89bf13424e145a440578176250405c857f088a02bc06c813724fa1b7c8a385cd26824d5c9aa81ed0ec61d843b5820b041a19d438c8665188e03e407a868300ae016408a80ff0cd619bc33690c1051e06541df80db066a0a8424d918e81b324ec04980a115b102be0008445127615fc05c80af091e024c0608523055632143b1876b0e6619d435b8cd72322199405b93b702ca01e409b8a531916261a03ccc4701f2016406c828f060a17dc08e811700f2295432040d98c8a19ac3b380ff022903460008c8a815f02ec4a08001127615fc22281731286178c64d93570ec6124405785231536335c53a8c8b135102be2229341127602bc00581c501422d1a05dc93b149a024c05d813711f902ee496893b089a10c405d804d00ae016405c809311fa034459e891f04c64344674811921ee0f6c38687170aee082c10686dd0e3619ec21680ff0cd619c4336828f0db20cd418182eb26f20f2c24e83bf052a0afa05dc0011276113406380b9017617542eb843106aa03e433186b7044208140ba864d17ea029a05dc355017635c434a806523b2263205dc35500aa352c88f91b8812724ec05d80d91282024c01a8943014222ec54c893c817724ec05d81098002326205dc109026a03644a080351286024c0058a8f0176448a084c001127612441448cdb0212125406c8941006a250c2d2809305561d8c1008735142e10c45489357113904d61fe893a8213024c06c8941001600d45a0894281b324ec049808b089a0c34068cb3d0385024e04081ad012502ee05c889a8127024c4a040afa73a285204dcbdf07624c9a049c08b1276113404980490862026c5108b39040e027c0ce830716c9026e08280af0136234a057c08b1276113448f409b890e42c204cc0b90209024e045845112750206050893a80bf171402d855b0641016e01b80c111ad00de11380c1006e2b7c113803701822194113803701822b4483488f90b561afc3b689a10b9a10e40244037806e089c3154037844e030401b805f09fe02043b186b700b502062d585170b95017e01b8227002a017c2ac82270182068c5d4405f844e00542ad82270b5603042e587630d6e00dc02dd09b1155013e0fa8fd4806f0a4c3b8851b052616ac0844001800217fc0ee402d86d60122000c0370262020401680bb0b3a180416d88cb12ee09840268d1d19f6344c64b83c3000100b601b805f094a017c02d802d0b0215f40278981006e024c1d58098812700dc05d804f092a15f42c286010b3a049416d812f04a609640f1405f806e1614300805f094e049471e812f00b617fc02780bb0b3e15f42c286010b3a2c2c16d92eb04a6076202fc39d006e02ec2b2851b00be167c2c286010b3a16840b9855b0c2a0ebc13e81d523be077c4a9895b047a27ca02fc12b006d013e016805b06aa00dc24a80bb0c02159428d852f0ebe3fcc0ef804f1792330c6598cbf1aa632bc02683c503d20f22027c59f0b3a168411e8173009d00b6016805b00be0e145f580bb0bfe18042ce85a101022f1425b809305b62ef45674093826200da040c125006d017e05d8564809f2d040ad402d80b602ec2b28381070a14bc9f3808106aa167c2ce85a117822f8c9d381d5005a017c31f87090126066405d93e700b60d54016805f0c7e1c2404985ff096e04d404d804f273234e2027c05b06aa02ec9f3805f0c7e1c2431a90ab0aca146c2cf859d015e4e6466f8cc318ba07ac1898343039603ac02781b1190e08f204dcc5901d60412049c05b06aa35549cc8d4e810304bc01b405b81020344024805b06ce0de46a0408181a2012402d80bb0aca02049ec405b81a2012405d856517ce0d7c1b58be101022f72027c09300b500de05d809b27ce013402781e10bfe167c2be859d0b06036468584b11aaa) (q (ReplayFast.packedGroup 6 0x18c024843900d2030415587630d6e002c0448cdd06024fac04c9103020a292c0d58a5a820f030415587630e1e018c024902d087201a402e8733001617cc60b8ac11316170405a8144814f01a402e80c105561d8c05386fd0aa62aac24f88ea814f03041558763061201a402e80a7093e2522053c05d12b901a602e80630092030415587630d6e1d8402b89e300d243fc09e80a702ce136493740a7827a01a406082ab0ec61adc88180b900ba0c24449406980ba278c09e88f10aa601a4060405d82e605ac03180490112030426a85c5020e031c24880d10ab2056c800805d0ac628b4053416b8b8a05cc130806309aa1d5c0ad81790092158c0b541798ab20d3a0b9c063011213542e2820102b74ea42b240819536249a031c00d01820aac3b186b700c60204083840b0351041e0b980c10112041c42e8ad313560a3414886971f75041e06385c504c2041a040c0630bda003406082ab0ec61c3c35b80890922034408081a300ae020402e910320b2239202ec17310ba2b4c02e8fba80c7003406082ab0ec61ccc3b4800b011217140bc849104b603440ed826103c243e4180806302b60e7c06141e18d6e444c88188f083b7096c00680c7034620dc031885a82f300340b9808902f230dc9b44179801a17140b983a50182002c1308c77027e031c26a8553132a444c739415b9ff6076c50b40898466022209ec48500ad022609e808901820aac3b186b702b620fc87f919112fe309441e415b8112030415587630d6e102c4588099220504f604480c105561d8c399800b006a13548cc815b0466022406082ab0ec6154c3b08fdd0e9204f414282111a5e05e4460413d827a015c06082ab0ec6154c95a88b0827b03041558763097a154c3a486b709aa056436d813c83bb11dc02b41d98caa462407d849508c206ce8f3805682cf16a4607414587ce33744ce866106024aec0d984e482173294601408981120304155876d028a0a2c24881670216154c2ab84d5017612cc4ea884112fd059e044828b01820aac3b1811502cd051626a808901820514155408989aa017c0ac81dd03b2015c06082ab0ec602240068b3f01820aac0f1883b03c220c20f1c5f705561d8c05c9191035623ec0f0899283570aac3b686e10ec619d400581aa83c31d847ee924883bb056406082ab0ec6155c0b341d981820aac3b1800b02b2335c02b80c105561db437087630e1e1adc33a800b134e297c5759059105e23e411281ab8cbe04dc0d582c083970d542eb92cb06a2175c04f85eb0aca0b3c03580a3081e270a0e2c4510115070e09b80b9093106e654e86b8836b056402b41b3897209020d6c0bf182106ae15d86428347124406c419b893e195a0cacd8b08c63762039c345072a012200bc019002e006c039821b07e2027208dc1630ca103de240811b001a0e92000c00101ed05f60008b5882f700040bd41758002213a0b4c0010fe102460008090829f0004441413580022bb208bc001227104560008ab6821700049ad40ff80022fd207cc001262503c600086b281b700045f240d98002404a061c0011fc502be0008bfc81470004302409d8002166a006ce1503f200344d081691342252a020c23523290036000831d0926003457487570082423c05784a9036a0e5c28d844b088e113c218807b0772004406c8fd707ae030c0b880b50146036c130813f073e351432485c101e202749a240f196b6129c76887050c4e3e8483c40db8002292c88591df053503660068ae9211e0c7424980af095206d41cb844b089e01ec1dc8355003a0e8492d8cdd0b2235f400887570a36423c2498261027e0e243a881771fe60ebc29e80bb03b6036c500888b0996053a05dc00119b502be057831d09260ee43ab8559075d02be000800d15d201ec24985ef07ce38341888e2b004635f4130809d04e9003618e800d01f23372006c00d1fc2493a006c493063a03e420d83d915d2423c05d800d141200fc1dc839d0866156c5ad80af027902ee18e849307720ea468490fd089e02ea006c0d9063a124c574908f01e203e4504841b001a09843a882451a6902ee05d89b481f3421457440f1892617b40008b0c81b73bfc77c8d9702163c0206cc31d092615341dc40bb97820e6a057c0570d6a1afc824876d08ca0aac38240418b324aec02091d6813b0f9c057408182e60aac3b685c510a2217c42089ee80e7006400d84d280872234024400f80e6171402480a10086020404e800f02e6066c1d281c516be249c31188b68137123402b4081809201cc0508043033605cc2e284c50102055400881ab205e156412c82b7017641f47bd82431f190206039808100860124050851b0a9502062ac800100e62f7c26285ed00860124050819b20fa02042b282ed0136186a040c173252a2f7c18080a101e2173402b87630e1e44cc490404380e602042498042810301cc2e2809d00221962039c0c1006f01cc040803713f1020603980150ab6020203fc00100fe29fa040c073006e01cc0408015009229044b680d9144a10e48db87610e32056402b93250ab228ea06cc9e5022e1a42040c0730102012401b8a4101b227946548117193503660008287006e00546588a32810301245348173010101ce0248073018229a401a808181b21d8c35b91252736036a039c0c100920c9403980c1006a03fa039c001022a) (ReplayFast.packedGroup 6 0x2f481a88ea8187252447580c31179035600b807100620e942ad802f000200dc04ac2070471005e038816b005e00042e080310ab600f42f5817b002e423c876863103c9005e01780010b820ad401e80310bd615740a780d50426073c36185d900e211541aa855b02f6212c4fa86070252005c2ad802f0aba075c0b881d5008a28c200bc2270dae041400980171ce239bc10b8e6d012a00ac37a40318ab600c401780010b8201c442582830aba05ac287804906a201ac36b83768063035c017803d00ae0f7407e803081af00bc000917d0405019615a8aa4807b00bc0078000805f053406882b3005e122c2528064805f053417382b30ab600bc14393690aba05d40c380bb01ae095c102812b0bb609fc02d8191007905d6648814d80e205442b282a7040503360959284817738f406b40ab88920ef203ec05b007b015c2f3820f045e053401e81f910aa1502028c2070399005e6c98d7b1b2a361c0c08d98800302ac05d85b9019a17ac2ae809f0002156c00b853900920d4403380510bd601f2055c0bb0b7202ac2ed40f98092027c2eb915501b62242000c0bb13ea01c405d80010ab615742dc8c5b06a2012404f85eb0156176c7fb91c722aa0414325817525be10a455840ab84ae000605d85b90aba022c0008c5b009202ac0e585da815702ec15680aa81b705bc0248bf71826192c17481fe8157022c2eb85b922920a7203ec0f90661000605d80010a72022c0388454800302ec04585b90bb6156c066800102aa2c242ae818d00e217ac2b293690506036c361845501560edc03e801b146102ae1dd83011492031c08280ab0e7a0df20aad08f0d2a0eea094c55b0a7216e404f855d0bd605d496f85451461033605d85b908460334145817c819b02ec06680bb00e212342f5926704a2095c22a8ff6819b14e49b492ca80a301441a240c382c643fc35d8745278902ee0b5807180e2066a027c1630aa61d747f283010d763fec39b834700ee466402781c880eb02e401940718ab617ac0618a610946048c0388065830e185a025d27b00c9002600491f503aa0334224802300f6012a032c10900ea001610080bb0252068c00290a900f62c2c1658065073d001609481a30bda0a2408a8087000a308c0f680c7211e1932094c087017601240aa822f051200cc22e929b00d61a2c05181ed018e01a40e0830702be16347534087949602ec04381291096129c0fb8289230a01ac3474129810e0a2472f82a90eae4cca043ca4b00ae02ec14482010eb604c424980a30252021c8548c3500721d6205dc18500b60a2405d823b0bc20a5c0b5423b85be0aa412e4239897e029a0c2c00d047214f40c285e10ac204940c39170847314bc9b44237801a01a211ac291230600ca119c0a1045d002e0058b52845f002c4a9414d8016053203ac00b00e9021600580848447002c3c1421d801609da10dc00b04e100c60058030841f002c4ab4207801608f20fec00b14dd07ee00583f883f3002c30e41f780161c120f8c00b139907be00591f083db002c44441e980162b220f3c00b2555078e0058d4883c3002c66741db801628aa0ecc00b151106ae0058b708353002c52e417380162b920b5c00b1295059e005895e82b7002c4d9414b801627120a2c00b1321042e00589d6820f002c57a40d980162ab2060c00b170102de0058ba6816b002c5b040a9801629ea053c00b11e5026600589ba8113002c49b40818016231203cc00b120d01a6005892880c7147c024405f8b820a7a02dc00b12b500de0058047139900d618c830a802b0f9c02b400f856a0b62005c00f05561d8c35b800b002a00d405081a8806b0054005800f05561d8c35b8035016a028412540358016003c00a82ab0ec61adc8e2815f0142147200ac00b001e0aac3b1870f014200544908729125d005600580a1001e0aac3b08719001a3cb40ac82390092251c02b855b129a1014497400b801e002c4a28015092200d40ab88ec806b0aac3b186b7001600d200ac00b001e0aac3b186b7002a23b401ad1030172208a00ac00b128a2404248800f05561d8c33a80d100be056445f805712c212140e18822801f002c00a8035001e00dc4a288d511d6253414c81f70f0e052a01bc0a10016171401b400f801e0054005805b0a86251202dc5f10345003e00585c5001e028401bc03711ae003402d400f801625144ac800e80b7248c1978032802b016c00a84c51bc6003a02eccdd00ad002e04480c105561d8c38780630092002c2f8828700ba030c0ac8057173e248202ec00b24f60222005c0c105561d8c3a4806900ba002c65284188017017406082ab0ec61d2404c800b0e6643e4180810b0749017604c80c105561d8c2fa805d0102030415587630d6e01e488180b50112002c39986c900ba02642fb80690bde1d847ee8b07028a17042e18bb303b22e740d18aee80f301a404480c100160aac3b187330d6e017404c85f71fd205840b285ef00c601243b586650cea06c44a880b711d602a454381a314b601e43788aa280f3117c2e18145016a041409b80788133029c04c805d01820aac3b186b7150e440c05c8892814f030415583e50ec5026606082ab0ec61c3c0318049205a01a424685ef00ba1adc3b6800b0112135408380a7217a07c406c8099016a440c7f840d994f2210406c88f88133017408380a703e2)))) (q (q (ReplayFast.packedGroup 6 0x284201fc00b006a47140058035014200fc279853508b6458a01fc0351cc6002a01ec015030100d600583f3006a08dc0ae4035806a002c04381f8806b00d40058087001a083c11784bb040e139c39d86bf02de14ec10783511e8602948c381da806b002c043816f040e083c11784bb007a00fc01a853b02ba069c7a18033014a026405c855703a100f6005808703e2081c107800105de08bc01a815d0436294201ac00d00150046027822e8017002c002800102ce178c0088035014201d410381d2806b01a404483db0002059c2f18011074a06640f68c9e804708341e9400b801600440db80688017002c0088023028a012c0d481e9039d008e00581b10002041c2f18011001207a40b980a1040e44a2005c301004600d400580230142081c00481ed00220794894400b800202dc2f1814b00120044005938523964154117815f16ea4a6a01ac02300120004008815b016a178c2fc867b038600ca011c0090002004402581ef004602d41e880a88047012c00880a7017e073a008c001004600440fc40238096029c0028011045e154c02d85f30ab2083c01a80c1004602d201ac035046a23ea01ac011045e17cc034802384120f6c9de935e8023028449080a1000200d40bc802300b615540a581ab00de004405b817311d6144c1488741035a026c01e805682f3008c02d8555000a02840a54045800a052a01ac0a10046016c2aa804b0295008e0508a0508a64a6c0008045032200d40bc80230342156410780a50355008e26280650aa2069404d85ed014609cc0fb832d004506860ba82a31f81064603480450142281494d84c503220764171823100ca0c0498784fa832317dc1ed800b0802407412540458096029c034804505c6026a022c4c5244a4d7c17186b500ca438c2a881910342317c07d8023808a01f401e8022846703ec24a81b281c7369c76080e31cfd08b60b7842105d23cca112c13d14c63a6206dc0db024e1a1210ec0d31e29085e43b8d9f029e3672101c185146e04f47c58ee908c63e120ffc1ff1b8204f47be41ff82a604a46e141f9845e155c04041f7813601941dc41e58002178c0b341e39dea3f2c2318fc683c335d475981131d51043e7248eeb021e3a6a0efcecd1f2203ac86d8dc683bb37b42318df283af030c6e1411b8ab2016a028c0bd023500d683d8034808b0114028807c830b06147c741d586a62a3400f801b09f1074e0049128839f002480c41c183823a820e5cd71029a3a620e4c15306a23a620e0c1c11d2e41f474c81511d3507060808e9a836b022c2eb87da80eb01d400941a39e62369c09e8f32833737e45328d90830f061c78a8f1f0226367a0c3c187027a05446d241879b3a045478c4075830601d2070cecd01c23c1a0c2cf9308c63baa0c0c03703b905f600a8037082d05ee0c181d282eb078c05b405781f6015a0b8c09b00ca023a024c3370091056619c804882a70d5c024415186c201220a7c35f009105361ae8048827b0d8c024412986de012208ac37b0091044e1b48048821b0dcc024410386ca0122080c36d009103e61ad804881af0dd402440d588820122066c3590091032e1b8804881870de402440bb88760122052c33b0091015e23c8056811f11ec02b407d88fa015a03dc47f00ad01961d5805680bf040c02b4051875a015a023c3a700ad01161f68056807b0fbc02b40378916015a00cc5ef00ad005e00c8044801f0e3c4c2400982d608cc242805702d6045426a800f001a00dc4f3834b001201242409001002e0a2c130810d13622d9c44881131b0246e200bc5c702d500262ac816b00e2003c0068049002e083c0b5848105de0214117813d0012042c11680c08013083c01e8495001a012428f86090f0a211c004403d988212d201bc4850369005e09e801702d6127c2b04017820205aa007c48700d1002617e805a8003003c00081590012003c1598000801301c400481510c2d00260048037001e005c01e85b90bae34ea01ec037001e0962004c55b00e20544095800f0002005c2f591c10d8604940288009007a14d404783e30439002600b80090aba011a028c01700121574065803d008f14e41a880f91fed00f600480170a3601c402d81e100a100de00780010ab6002473082850bd646140c380cc801f002400b855d008e00dc007857b0a75003e00b800f0bd6028c01b8009008e157414580a50a7500de2ad80170a72146c0048047045e081c2ae820f006e349c39d86bf0079003e2ad8009008e005c28d8481001e14e402d805180a208ba01ec0750449003e004800f002e1574023853b0bae0ad40a9400f8aba0d44004804700e20124035816f27c6288a004c55b001217042dc804b0001002600b8011001e000414385eb230a0564068855d0ac600240ef863d03220edc03d83b501760bfc10283510a7201f2007c00f00ca005c008803d045e154c2ae820f0bca146c03881e100be0c049eb405f802e0044038805f0a3600f4117806503c207340af85630aba17ac29d800d02f6020c9c181de807b041400b8539009201c42ae884b06a204fc4a386d7007a24ba032c84b002e1574038805b0a7201241a8813f1ec6228c5ce8b6f007b10ec19d80319e0a175c78b402f898e012200bc5650ab600bc0008017008e01bc03240178ab600f402b802f000217040388031002e03540618923020a) (ReplayFast.packedGroup 6 0x3b3407590c51b8d01be07780e51e0e0484766406596ae0012028c005013e2554082894d000a0504032892b00b203540284065929a017631d800480a308c45e988f50212231a027c49320fa0bda021c06d21b6017200cc921000a06bc495800311f2006468781048033233c002800311f2000449585e3013e00640098105200e239402181091241010e491808125ee44a200cc1050016000c00280b911f204dc2428019074a06bc24085bd124624ac07b8d2d11ca08440848135116e01940278926802f001404f89228007000c0028051002e010a001c005013e2514001801300de02141d28082810b001400183a5013e000449592f70102178c894406f800a0144037808a810700140288255020a2354858892e80a3000c009800500a2000c0638079020a021c04181c5010a001c04493691d42251c2808e9906a6007c18780df1cfe07542508e548113001429c8083800a021c0288003018e01e4045843100d607046b880831d32072c052816c810f001400180c700f245f4043806b1ae23a6c0418024810f025c002408580f20632041cbf11d2e04a474d40518006247403c8933000a01440e2892e80a3001408280030026031c03c809f19923a6c45c893103920142040c8b70aae248a021c1b5282500966b8813d1d31005e00185f10032031c00b86390c9a03f47dd4017800a17ec0458017071a22ca00bc06b0006031c00180130c99000e002808b002e01bc002808b002e175412a8043081e10242278003024e04bc056812d0276027401289d280070014045844f002e09540c1808100060b4409d869281030014021808b089e005c03685d70826292406e406f8bae4da200bc043002e4774002808b0086103c14480811771005e00b806e81030014021808b089e01b41cf4017800a022c021840f1dc60a2404f82011c2e055c00b4079a5a60012037c06f000a010c045844f00da4b4c83e8323000a010c045844f00da4b4c83e89c1013e05bc1cf840f0826102415c85d101b603c40908125000e08b4057808d020a038c8b382250452299c6b381eb037609e2037c0050116113c021806d22fa14b45f8806f013e05bc17481a280df00148be852d00862fc4045844f00da104c0c1809f01b605bc090807880870014045844f00d60014021852d0116175c22783510125010e002808b089e01ac002808b089e01bc2ea804280f34f8c071406f800a022c22785db00f20b44301917d050a02040374079800a022c22780792309020688492b9083501be03c816900de02040418fb48103020406b80f91bc901be0378115020205446eb406f80de37840a98dea81073efc0a68df48103376c7698f0f01ce041203cc4f50cfa0404343407580ea01dc03c808101ae07746c740819f5a118c7764079822a04040ca407780ee04540808dde80ef37cc06b8fb280eb066c777812903c501be094813d1f5501a614385e880b702f408c89388097137490d4029800a13fc29c8029274e0dfc1c38142808b4c54453403f8a5a001201acf411e96053c7a340338d460012008c5390009002e04f8004801323ac8088b72800b021400280330356052c0058033000200440ba85e70012003401a822f0aae1c2c81d90290e36058c12f8567043e032c8c740058002012c002803f006602dc14888ea800b00cc0028172807f00040258033002202dc0d5874111d500460008033016e002c008927b002a00cc0048493045e178c00592e1029500460008033016e00cc4758005006600441488172802300040f78033001208bc00885af03550046005801101f64dec368878b0bf21ae42a98495007e016a019c045000a01a400580350eae0984019800b001a01bc72f80b90456474c1a58e991f0e104c7fd803903fd01be4bc8d1880d3048c5854045800a0024005800d006a0004019804503ce07c4034806f028a026411186fd214e02ec828871b085a463c215823280df01140f8800103ce00cc004822f02c6071a034c001008a016c019822f021602e402740458066002c0068493006a0004002834100d2041c0858137008a179c64e8125007d01a62f180450132178c0228005028a00cc11181370012002c0068493006a08bc2d78559041e057425d80690e7e1412034c6750e46047403b83bd073a48d403240458ab208bc0b185570012002c006815d196d00d60008035001600342f181e70ab207ea01ac045006a002c0068009045e097c04c80a5041e15640f88207196d011601a800b001a0574004822f02d6445c2ac839d0106016a01ac001000a012c01a81fd0002059c28d80890b5e00142b281f5235e01e201ac04b00160034004805300d200d40ec80a502b201141074035800201a403a804b03de0024117808100de210401a85f881030014005800d041e02940c588fa80eb00040b3406f800a01e2034c0050002012c0fe40458002012c06c81d9036208bc022803524e90116000800b000a06a40f7822f008a00fc01e805b073a154c0e6920f1fda21340b08138808b000406c81d90b5e08bc24a8633006b154c08d40118016005424981b300fa125403286330aa6016a002c04500ea001401a805b0022020201ac559006900460508010808b00d40058087008a3cb4612822f0aae002404a4057892600540328027007f019401e4035800a00d42a4803e806b00d4050800b0726)) (q (ReplayFast.packedGroup 6 0x498a007c06702650026000800d004202bc004804300aa01cc4a68025016e00540078413005a125409780b1111e027c2d788eb052206e2016c0af016e010c00784130366049c06e4015802a00dc34d80790079009602a8073129a23ac0048043002a00dc0338415223e009409880d30522025a012c037002a019c536807502f9002602a8073004a046c02280090105009603980e705463c7401280771e22019c016812909260fac6d0402580e6039c1518f1d00da00946d1806701863c82012c02100e602bc05b8025023624ba012c06d0546292403d80251f7a04546f4407b9f9637e409e8fc480ef01ec03b8fca80f701ec03bc06b00ed01ee7dc812900d637e203cc69b004d01d693281b280e7123c04584b680e317dc1fb83f508860882020c2270041001e020800680df06fc0034069816a001a033c08d000d0196057802080ab020409280ea802700fc009403b872e003a009c0810066004c5248033015a036c009869b00d612bc256811f00e9004e05680db021601ac06380130053021c0148151022a35ca014cd79027a3ab2012c151022637ca002c005021d00860428006803b001c0108071020a007400981b1018e041c00580d702de006402880d50bc6121c09b802503ea00a40de81bb195500a60038e87011a1592012c487026e0b0408c86dc8043041400980c70102002c0d8816f01ca4f8c736401d803a041200fc069000d007604b8007002602840d88085090e03b406a800b018a040490d400f800e01cc0468110800f019400780b900d600740498007003a003c03280b900d6002c5fb8024800f001c00780fd002500760078065017201e41a8400f80f2003a00dc083026e223a007c007015e03e4003806b00ca1154057800f00360084109834f2662024c2048090803701540358189003600741a881fe8037001c00d806508aa01ac0378127025e06cc1a880932672080a00dc06508aa01ac00d834f0656024a00ec065003a13545fb800700d6043408e400f800e16442fd839f001e03ea00ec00b1289001e032803b0176048488480a9017201e40038885020639ca003c00100ca00ec05c80bb024e04bc09680df003e01ec00e8079031e00a41a98011000e02cc2b0808f02424424054806701c239ca047c49702e101ee032803b017601e406f801d031e04840969109024e0004499802901ee158410c8684807701e41a880bb00ca27dc02a8127025e4ae40ff803b024201ec1d9868480eb01d4047407b840601ea05dc06501e602a4035807900ca03cc05480bb0a4a104c1a78092817702ec040811d8c960412079c0bb018e020400980e71ce502ee03c80650116004c03280b900d6019404580c701720d44012c02500a9019e56983e9052603ca032c065023a019c05d80551826053c01680bb13f63df208ec03308cd019e01980bb00ca015408e806d00ce3e0400d81530721047609c811d17e2075c7c44139827200b40618dc082733e040948dc8823b053c09e8dc8821b048c12440d381a60434061814f1b9d034e6e88f9d01a63e8a086cdd3027a3e7a01ac00b02de000402282e90069001628d810d018604f4002411b892e2532087cd9f043a3c6a027c033009d01a6008810701b500c606380868007000c034400580620012086c2170009042e0bd800482130e0c0024107800629da081c00311150406001884881fb25a400240fba2ca001207cd0c9000903de001814881e7000c42e40f180062652077c003140103b697a800481d724fc00240e780061b5a062c00301890396001842881c739ac00240e180064e9206dd39100090366002800325f1035e9008004819b4bcc00240cb98b60012064d25500090306821800481773fe400240b988a2001205bc5d9000902d62e98004815f16f400240ad8b760012054c44f0009029e00189008143000c47c409f8006218a04ec003120902662988004812f000c47f40958006240a046c5d70009022e226800481131b540024087800a00e429c8005007205040008087000604fc9d28e78810f000c0028089010e00e402a860700320f6c04f808b074a095c53b90430862100438b86bf0496023410880d1050e025413d827d032e067c0bf812726ca032204ac003000a021c0458089074a00e402a8a77208610c400c83db08021c5c35f824b055e095a046c16f27c63a12045c005000600e402a8a772721012e26f804a811300e402a8003000a095c97a892e810f00146848039800a021c759850b0072022475480d3182635d2044c03920fa0014043852d1d6500e60028055010e3acc28585d71d4a04340668d751d5200e43518cf70775021e043851b1d52078408180f91d5e1a547524087a23e3a9406b806b1ae9021600182568107000c47d4081800604fa037c005042a00742de8189049e04b498340618002014202ac105000a0154040806f0842077c6ad800300c204fc783408180c20484783406180aa01bc6e380f301da2c447c88e9b0076024c097869b024e06140d9854506950156002806f1b8e018402a406f80de3c1c0408f9101de431474d4081800a01ac037844f010203840638e9a8103423c8628127021d01be0028003218a04840358e9b1d9a03947c88451027d0156001805501023c1c09f806f02421082040c05501da2c448848e9a80df00146ad80051f22271c0378e9b2212) (q (ReplayFast.packedGroup 5 0x2600580088007000c490400d80060e92004c0030002005c00c801b090e02fc01080af018e00740118491200200e43268009009a04a409e819d080e2f4c2bb8579040a082c106870d005604d41ce82eb03250026004800d0209008e00b8944803710c406a80331151005e00180170032016400d80230862019c0408003074a000400c8885018e040c615804b1cf9008e0018001003222140638081020639ec06a81048037005c00d80671499006e001800106a201ac44280c70051005e0018013007e00cc00b936300d6031c00d812f01b9006e52482e0802f000c00c8003074a00cc2188559007e004c02c8017017e012c0db4017817e06dc007c003018e03c473e4009814e000404a8003007e156405680b70862028404e8553090e02fc0024001802e000427f800900c2002c053801b11ae02bc0828023017a003c2438137050e084403781190cc61b7407a9173057d006e00580a724a61e1435b937c802f000c000800b003a22fa004c003002e00060048003020a019401080bd004600042fb83a501da018c02c91970e721c5400d85790805008e21880c101a9000608280bd0042019400080510082008c0608431000a012c0018105017a00c400880c10862000402885ad09760464002873f0f0a1414283860b0666014c1e280250602138c01d92c1218a3a2a012c1f3051a05dc08c8663017a486c13791e9040a43bc12982dd019e4db2011c0bd0b5a12ec031805901aa45ec389870d0e6e1d0c7ee84e90a0a141c0b2804904de008c305401b80b2100c038826e802b045c1e6400f814e401c476400d890e04dc02d400980060062002d0550ae215cc8224003800600342ac800909261d5c05540038006003c004849301a247748eb4003801a022486d8005001a02b407180b7082600544b98055011210441a0802f01de00240018163003617c4007828700fe1494000855908920384013803d092e009200ac005001a02b405b84110029003602e800d00d600341a88055000a061c01680010546002c00680050036040c077811b014a018c7e2402d801e00dc016807d0002002402b8047089100b602f8008802b00242f880a2801f003c002858b016e02a40648599001217c407f803a801f00142c580b7015201aa002c06901960014033804e800b0024010821100d200541d080050026048c0908424800b003c033802d01ce0012016c06710cd00560078067092600240be8035023e049c095801501d200b201ac00900420abc1088069006a004c09082f904a500d60338493083a00240108211055e45348ee800f028d00b60688034804b3cec6d8814d1e81005603384930256) (ReplayFast.packedGroup 2 0x18009000204248478099070e02b406c8007000900060008009003e251a002c003001204241c68559015a0f040aa85fb002a026a001c00b0012005c00880990ab2033400681090862004c0018105017a0014025800e802f0044004800b019a2512008c0110002251a008c0090172002408480110731)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32862 : (runProg 6 (evenMask 217) (s32862,get4 s32862 0) p32862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h48 h64 h76 h78 h79 h84 h90 h102 h104 h107 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4627,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u120 Z1223 120),Z5444,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2159 u58 58),Z6044,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3206 126),Z6887,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4861 u48 48) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1498,(R (R Z5552 u48 48) u107 107),Z1498,Z1498⟩,⟨Z2348,Z6268,Z2348,Z2348⟩,⟨Z3472,Z7087,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5121 u20 20) u84 84),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1712,Z5668,Z1712,Z1712⟩,⟨Z2623,Z6508,Z2623,Z2623⟩,⟨Z3665,(R Z7434 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z942 u20 20),Z5235,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1847,(R Z5816 u107 107),Z1847,Z1847⟩,⟨(R u121 Z2951 121),(R Z6759 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3880,(R Z7744 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5473 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2196,Z6110,Z2196,Z2196⟩,⟨Z3322,(R Z6922 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4884 u48 48) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1579 u15 15),Z5576,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u79 Z2431 79),Z6328,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3530,(R Z7135 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R (R Z5150 u20 20) u48 48) u84 84),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u102 Z1751 102),(R Z5688 u48 48),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2674,(R Z6554 u28 28),Z2674,Z2674⟩,⟨Z3733,Z7483,Z3733,Z3733⟩⟩,⟨⟨Z1056,Z5254,Z1056,Z1056⟩,⟨Z1888,(R Z5846 u48 48),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6789,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4123 u20 20) u84 84),Z7780,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4804 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1378,Z5498,Z1378,Z1378⟩,⟨Z2257,Z6172,Z2257,Z2257⟩,⟨Z3372,(R Z6972 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5068 u20 20) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5608 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6376,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z7205 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z811,(R (R Z5170 u20 20) u84 84),Z811,Z811⟩,⟨Z1788,(R Z5759 u107 107),Z1788,Z1788⟩,⟨(R Z2741 u55 55),(R Z6634 u104 104),(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3787,Z7549,Z3787,Z3787⟩⟩,⟨⟨Z1095,(R Z5292 u48 48),Z1095,Z1095⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5964,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z3057 121),(R Z6840 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4219 u107 107),Z7827,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4830 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5522,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2299,Z6218,Z2299,Z2299⟩,⟨Z3430,(R Z7058 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z547,(R (R Z5102 u20 20) u84 84),Z547,Z547⟩,⟨Z1659,(R Z5633 u48 48),Z1659,Z1659⟩,⟨Z2576,(R Z6432 u104 104),Z2576,Z2576⟩,⟨Z3619,Z7300,Z3619,Z3619⟩⟩,⟨⟨(R u26 Z873 26),Z5208,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1824,Z5788,Z1824,Z1824⟩,⟨(R u119 (R (R Z2877 u87 87) u103 103) 119),Z6713,(R u119 (R (R Z2877 u87 87) u103 103) 119),(R u119 (R (R Z2877 u87 87) u103 103) 119)⟩,⟨Z3858,(R Z7613 u104 104),Z3858,Z3858⟩⟩,⟨⟨(R Z1125 u118 118),Z5423,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2100 57),Z6002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3124,Z6861,Z3124,Z3124⟩,Z4407⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4659 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5448,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2164,(R Z6062 u28 28),Z2164,Z2164⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z6891 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4866 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1541 126),(R Z5557 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),Z6284,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,Z7092,Z3500,Z3500⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5126 u20 20) u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1732,(R (R Z5673 u48 48) u107 107),Z1732,Z1732⟩,⟨(R u119 Z2644 119),(R Z6516 u104 104),(R u119 Z2644 119),(R u119 Z2644 119)⟩,⟨Z3696,(R Z7449 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5240 u48 48),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1854,(R Z5821 u48 48),Z1854,Z1854⟩,⟨(R u121 Z2955 121),(R Z6769 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3885,(R Z7750 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1353,(R Z5477 u107 107),Z1353,Z1353⟩,⟨Z2209,Z6120,Z2209,Z2209⟩,⟨Z3327,Z6926,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z422 65),(R Z4889 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u79 Z1585 79),Z5582,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2481,Z6340,Z2481,Z2481⟩,⟨Z3545,(R Z7153 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5155 u20 20) u84 84),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u102 Z1755 102),Z5694,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2694,Z6572,Z2694,Z2694⟩,⟨Z3754,(R Z7512 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5269,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u102 Z1903 102),Z5856,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3021 57),Z6798,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4139 u20 20) u84 84),Z7799,(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4809 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1388,Z5505,Z1388,Z1388⟩,⟨(R Z2268 u48 48),Z6188,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3380,(R (R Z6996 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5088 u20 20) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1637,Z5615,Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6392,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7249 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5174 u20 20) u48 48) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,Z5766,Z1794,Z1794⟩,⟨(R u119 Z2757 119),Z6644,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3803,(R Z7559 u104 104),Z3803,Z3803⟩⟩,⟨⟨(R Z1102 u30 30),Z5298,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6844 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨Z4315,(R Z7844 u104 104),Z4315,Z4315⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4836 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1470 u30 30),Z5526,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,Z6228,Z2319,Z2319⟩,⟨Z3443,(R Z7063 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z553,(R (R Z5107 u20 20) u84 84),Z553,Z553⟩,⟨(R u1 Z1672 1),Z5638,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z6452,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3633,(R Z7355 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z897,Z5214,Z897,Z897⟩,⟨Z1828,(R Z5795 u107 107),Z1828,Z1828⟩,⟨(R u57 Z2939 57),Z6724,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3862,Z7639,Z3862,Z3862⟩⟩,⟨⟨(R u7 Z1132 7),Z5427,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z6012 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6866,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4443 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1274 121),Z5453,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2175,(R Z6082 u104 104),Z2175,Z2175⟩,⟨(R u119 Z3254 119),Z6895,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4870 u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1557,Z5562,Z1557,Z1557⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6300,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3506,(R Z7118 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u102 Z1739 102),(R Z5678 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u119 Z2652 119),Z6528,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3710,Z7465,Z3710,Z3710⟩⟩,⟨⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z1864,Z5833,Z1864,Z1864⟩,⟨(R u121 Z2959 121),Z6777,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4003 u76 76),(R (R Z7759 u28 28) u104 104),(R Z4003 u76 76),(R Z4003 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4775 u76 76) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1364 u28 28),Z5487,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨Z3339,(R Z6936 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5059 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1592,(R Z5589 u107 107),Z1592,Z1592⟩,⟨(R (R Z2501 u104 104) u128 128),Z6356,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3550,(R Z7164 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨Z2700,Z6586,Z2700,Z2700⟩,⟨Z3775,(R Z7524 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z1076,Z5273,Z1076,Z1076⟩,⟨(R u102 Z1955 102),Z5864,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3031 57),Z6803,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R (R Z4163 u20 20) u48 48) u84 84),(R Z7808 u104 104),(R (R (R Z4163 u20 20) u48 48) u84 84),(R (R (R Z4163 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4816 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1392,(R Z5512 u107 107),Z1392,Z1392⟩,⟨Z2285,(R Z6196 u28 28),Z2285,Z2285⟩,⟨Z3386,(R Z7029 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z503,(R (R (R Z5093 u20 20) u84 84) u107 107),Z503,Z503⟩,⟨Z1644,(R Z5619 u107 107),Z1644,Z1644⟩,⟨(R u121 Z2551 121),(R Z6410 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,(R Z7254 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5179 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5770 u48 48),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R Z2770 u118 118),Z6664,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3823,(R Z7588 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z1107,Z5303,Z1107,Z1107⟩,⟨(R (R Z2053 u38 38) u56 56),Z5986,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3105,(R Z6851 u104 104),Z3105,Z3105⟩,(R Z4343 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4842 u48 48) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1478,Z5531,Z1478,Z1478⟩,⟨Z2330,Z6244,Z2330,Z2330⟩,⟨Z3449,Z7070,Z3449,Z3449⟩⟩,⟨⟨Z561,(R (R Z5111 u20 20) u84 84),Z561,Z561⟩,⟨(R u65 Z1694 65),Z5646,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6468,Z2596,Z2596⟩,⟨Z3642,(R Z7378 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5218,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1832,(R (R Z5800 u48 48) u107 107),Z1832,Z1832⟩,⟨(R u57 Z2943 57),(R Z6738 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3868,(R Z7733 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z1143 7),Z5433,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),Z6020,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4563 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),Z5467,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z6102,Z2186,Z2186⟩,⟨Z3317,Z6899,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4876 u48 48) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1566,(R Z5567 u48 48),Z1566,Z1566⟩,⟨Z2415,(R Z6312 u28 28),Z2415,Z2415⟩,⟨Z3524,(R Z7130 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5136 u20 20) u84 84),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u102 Z1744 102),Z5682,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2663,(R Z6544 u28 28),Z2663,Z2663⟩,⟨Z3716,Z7472,Z3716,Z3716⟩⟩,⟨⟨Z1044,Z5250,Z1044,Z1044⟩,⟨(R Z1869 u104 104),(R Z5841 u48 48),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2963 121),Z6784,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4027 u76 76),(R Z7764 u28 28),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4782 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1372,(R Z5493 u48 48),Z1372,Z1372⟩,⟨Z2250,Z6154,Z2250,Z2250⟩,⟨Z3353,Z6947,Z3353,Z3353⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨Z2507,(R Z6364 u28 28),Z2507,Z2507⟩,⟨Z3566,(R Z7192 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u14 Z772 14),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1770,(R Z5753 u107 107),Z1770,Z1770⟩,⟨(R u120 Z2709 120),(R Z6610 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3782,(R Z7541 u104 104),Z3782,Z3782⟩⟩,⟨⟨Z1083,(R Z5279 u107 107),Z1083,Z1083⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5956,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z3045 121),Z6816,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4183 u20 20) u84 84),Z7815,(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z159,(R Z4825 u76 76),Z159,Z159⟩,⟨(R (R Z1442 u84 84) u90 90),Z5516,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6210,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3424,Z7049,Z3424,Z3424⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z5097 u20 20) u84 84),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1655 u128 128),Z5626,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2567,Z6422,Z2567,Z2567⟩,⟨Z3613,(R Z7285 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5186 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z5775,Z1820,Z1820⟩,⟨(R u120 (R u119 Z2852 119) 120),(R Z6680 u104 104),(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,⟨Z3837,(R (R Z7592 u28 28) u104 104),Z3837,Z3837⟩⟩,⟨⟨Z1114,Z5418,Z1114,Z1114⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R Z3118 u128 128),Z6857,(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4391⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4847 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1490,Z5547,Z1490,Z1490⟩,⟨Z2344,(R Z6256 u28 28),Z2344,Z2344⟩,⟨Z3456,(R Z7077 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z5117 u20 20) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1701 65),Z5664,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2610,Z6488,Z2610,Z2610⟩,⟨Z3649,(R Z7401 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z935,Z5223,Z935,Z935⟩,⟨Z1836,(R Z5805 u107 107),Z1836,Z1836⟩,⟨(R u57 Z2947 57),Z6746,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3876,(R Z7737 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R (R Z1204 u20 20) u56 56),Z5437,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2149,Z6036,Z2149,Z2149⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6881,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R (R Z4595 u48 48) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5445 u107 107),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R Z2160 u58 58),Z6052,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3209 126),Z6888,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4862 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1499,(R Z5553 u107 107),Z1499,Z1499⟩,⟨(R u62 Z2354 62),Z6272,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3491,Z7088,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z5122 u20 20) u84 84),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1714,Z5670,Z1714,Z1714⟩,⟨Z2629,Z6510,Z2629,Z2629⟩,⟨Z3689,(R Z7445 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z943,Z5237,Z943,Z943⟩,⟨Z1848,(R Z5817 u48 48),Z1848,Z1848⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3881,(R Z7746 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5474 u48 48) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2198,Z6112,Z2198,Z2198⟩,⟨Z3323,Z6923,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4885 u48 48) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1580,Z5577,Z1580,Z1580⟩,⟨(R u79 Z2437 79),(R Z6330 u104 104),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3531,Z7141,Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5151 u20 20) u84 84),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1752,(R Z5689 u48 48),Z1752,Z1752⟩,⟨Z2680,(R Z6556 u28 28),Z2680,Z2680⟩,⟨Z3735,(R Z7491 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z1058,Z5256,Z1058,Z1058⟩,⟨(R Z1893 u38 38),(R Z5848 u48 48),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,Z6790,Z3018,Z3018⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7787 u104 104),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4805 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1381,Z5501,Z1381,Z1381⟩,⟨Z2258,Z6174,Z2258,Z2258⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5069 u20 20) u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1633,Z5609,Z1633,Z1633⟩,⟨(R u121 Z2535 121),(R Z6382 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7211,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5171 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5760 u107 107),Z1789,Z1789⟩,⟨(R Z2743 u55 55),(R Z6636 u104 104),(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3789,Z7550,Z3789,Z3789⟩⟩,⟨⟨(R Z1097 u30 30),(R Z5294 u48 48),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),Z5968,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z6841 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4223,Z7828,Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4831 u48 48) u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1447,(R Z5523 u107 107),Z1447,Z1447⟩,⟨Z2310,Z6220,Z2310,Z2310⟩,⟨Z3433,Z7059,Z3433,Z3433⟩⟩,⟨⟨Z548,(R (R Z5103 u20 20) u84 84),Z548,Z548⟩,⟨(R u1 Z1663 1),(R Z5634 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,Z6438,Z2579,Z2579⟩,⟨Z3620,Z7303,Z3620,Z3620⟩⟩,⟨⟨(R u26 Z882 26),Z5210,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1825,(R (R Z5789 u48 48) u107 107),Z1825,Z1825⟩,⟨(R u120 (R u119 Z2911 119) 120),Z6715,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,⟨Z3859,Z7616,Z3859,Z3859⟩⟩,⟨⟨(R Z1126 u118 118),(R Z5424 u48 48),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2102 57),Z6004,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6863,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4671 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5449,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2166,(R Z6064 u28 28),Z2166,Z2166⟩,⟨(R (R Z3233 u55 55) u64 64),Z6892,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4867 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5558 u107 107),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2380 126),Z6288,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,Z7093,Z3501,Z3501⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5128 u20 20) u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1734 u38 38),(R Z5674 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u119 Z2645 119),Z6518,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3703,(R Z7450 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5241,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1858,(R Z5822 u48 48),Z1858,Z1858⟩,⟨(R u121 Z2956 121),Z6771,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3886,(R Z7751 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,(R Z5479 u107 107),Z1358,Z1358⟩,⟨Z2210,Z6126,Z2210,Z2210⟩,⟨Z3328,(R Z6927 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R Z4893 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1586,Z5583,Z1586,Z1586⟩,⟨Z2484,Z6344,Z2484,Z2484⟩,⟨Z3546,Z7154,Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5156 u20 20) u84 84),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u102 Z1756 102),Z5696,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2695,Z6576,Z2695,Z2695⟩,⟨Z3756,(R Z7517 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5270 u48 48),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u102 Z1905 102),Z5858,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3022 57),Z6799,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4151 u20 20) u84 84),Z7801,(R (R Z4151 u20 20) u84 84),(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4811 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨Z2279,Z6190,Z2279,Z2279⟩,⟨Z3382,(R Z6997 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5089 u20 20) u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1638,Z5616,Z1638,Z1638⟩,⟨(R u121 Z2544 121),Z6396,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,(R Z7250 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5767,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u119 Z2758 119),Z6648,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3805,Z7561,Z3805,Z3805⟩⟩,⟨⟨Z1103,Z5299,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6845 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨Z4319,(R Z7846 u104 104),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z4839 u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1472 u30 30),Z5527,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,Z6236,Z2320,Z2320⟩,⟨Z3445,Z7064,Z3445,Z3445⟩⟩,⟨⟨Z555,(R (R (R Z5108 u20 20) u48 48) u84 84),Z555,Z555⟩,⟨Z1680,Z5639,Z1680,Z1680⟩,⟨(R Z2585 u58 58),(R Z6454 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3635,(R (R Z7357 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z909,(R Z5215 u48 48),Z909,Z909⟩,⟨Z1829,(R (R Z5796 u48 48) u107 107),Z1829,Z1829⟩,⟨(R u57 Z2940 57),Z6731,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3863,(R Z7648 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z1135 7),Z5429,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6014,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6867,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1276 121),(R Z5464 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R Z6084 u104 104),Z2177,Z2177⟩,⟨(R u119 Z3255 119),(R Z6896 u104 104),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4872 u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1560,Z5564,Z1560,Z1560⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6304,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3517,Z7124,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z5132 u20 20) u84 84),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1740,(R Z5679 u107 107),Z1740,Z1740⟩,⟨(R u119 Z2656 119),(R Z6534 u28 28),(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3712,Z7466,Z3712,Z3712⟩⟩,⟨⟨Z1032,Z5246,Z1032,Z1032⟩,⟨(R Z1865 u104 104),Z5834,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2960 121),Z6780,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4011 u76 76),(R (R Z7760 u28 28) u104 104),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4776 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1365 u28 28),(R Z5488 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2244,Z6136,Z2244,Z2244⟩,⟨Z3341,Z6937,Z3341,Z3341⟩⟩,⟨⟨Z436,(R (R Z5060 u20 20) u84 84),Z436,Z436⟩,⟨(R u79 Z1595 79),Z5590,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2503 u128 128),Z6358,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3551,(R Z7165 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨(R u120 Z2703 120),Z6592,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3776,(R (R Z7526 u28 28) u104 104),Z3776,Z3776⟩⟩,⟨⟨Z1077,Z5275,Z1077,Z1077⟩,⟨(R u102 Z1957 102),Z5865,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3032 57),(R Z6808 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4167 u20 20) u84 84),(R Z7809 u104 104),(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4817 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1393,Z5513,Z1393,Z1393⟩,⟨(R Z2289 u107 107),Z6198,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3388,Z7038,Z3388,Z3388⟩⟩,⟨⟨Z509,(R (R Z5094 u20 20) u84 84),Z509,Z509⟩,⟨Z1646,(R Z5620 u107 107),Z1646,Z1646⟩,⟨Z2556,(R Z6412 u28 28),Z2556,Z2556⟩,⟨Z3609,(R Z7267 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5181 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5772 u48 48),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 Z2777 62),Z6668,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R Z7589 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z1108,Z5308,Z1108,Z1108⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z5988,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨Z3106,Z6852,Z3106,Z3106⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4843 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1481,(R Z5542 u107 107),Z1481,Z1481⟩,⟨Z2332,Z6248,Z2332,Z2332⟩,⟨Z3451,(R Z7072 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z564,(R (R Z5113 u20 20) u84 84),Z564,Z564⟩,⟨(R u65 Z1695 65),Z5649,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z6472,Z2602,Z2602⟩,⟨Z3644,Z7381,Z3644,Z3644⟩⟩,⟨⟨(R Z915 u90 90),Z5220,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,(R (R Z5801 u48 48) u107 107),Z1833,Z1833⟩,⟨(R u57 Z2944 57),Z6741,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3873,(R Z7734 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5434 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R u62 Z3181 62),(R Z6875 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1282 u90 90),Z5468,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2187,Z6103,Z2187,Z2187⟩,⟨Z3318,Z6918,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),(R Z4877 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1568,(R Z5568 u48 48),Z1568,Z1568⟩,⟨Z2418,Z6316,Z2418,Z2418⟩,⟨Z3525,(R (R Z7132 u28 28) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5137 u20 20) u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1746,Z5685,Z1746,Z1746⟩,⟨Z2666,(R Z6546 u28 28),Z2666,Z2666⟩,⟨Z3718,(R Z7479 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z1046,(R Z5251 u48 48),Z1046,Z1046⟩,⟨(R Z1870 u104 104),(R Z5842 u48 48),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2964 121),Z6785,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4035 u76 76),(R Z7766 u28 28),(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4783 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨Z2251,Z6155,Z2251,Z2251⟩,⟨Z3355,Z6953,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z5065 u20 20) u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1614,Z5594,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6368,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7197 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R (R (R Z5165 u20 20) u48 48) u84 84),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1773,(R (R Z5754 u48 48) u107 107),Z1773,Z1773⟩,⟨(R Z2716 u84 84),(R Z6612 u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3783,Z7543,Z3783,Z3783⟩⟩,⟨⟨Z1088,(R Z5283 u107 107),Z1088,Z1088⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5958,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z3046 121),Z6818,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4187 u20 20) u84 84),(R Z7823 u104 104),(R (R Z4187 u20 20) u84 84),(R (R Z4187 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4826 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5517,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6212,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3425,Z7051,Z3425,Z3425⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z5098 u20 20) u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1656 u128 128),Z5630,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2570,Z6424,Z2570,Z2570⟩,⟨Z3614,Z7294,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5188 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨(R u120 (R u119 Z2853 119) 120),(R Z6684 u104 104),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,⟨Z3840,(R Z7593 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z1116,Z5419,Z1116,Z1116⟩,⟨(R u57 Z2086 57),Z5996,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u128 128),(R Z6858 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4393 u48 48)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4848 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1495,Z5549,Z1495,Z1495⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨Z3458,Z7078,Z3458,Z3458⟩⟩,⟨⟨Z599,(R (R (R Z5118 u20 20) u84 84) u107 107),Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z5665 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u118 118),(R Z6494 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,Z7407,Z3651,Z3651⟩⟩,⟨⟨(R Z938 u20 20),Z5227,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,(R Z5809 u107 107),Z1837,Z1837⟩,⟨(R (R u57 Z2948 57) u58 58),Z6749,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3877,(R Z7739 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R (R Z1205 u20 20) u56 56),Z5438,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2151,Z6038,Z2151,Z2151⟩,⟨(R u126 Z3198 126),Z6884,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4599 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1235,Z5446,Z1235,Z1235⟩,⟨(R Z2161 u58 58),Z6056,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6889,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4863 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 Z1530 126),(R Z5554 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6274 u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3495,(R Z7090 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z644,(R (R Z5123 u20 20) u84 84),Z644,Z644⟩,⟨Z1715,Z5671,Z1715,Z1715⟩,⟨(R Z2634 u55 55),Z6512,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3690,(R Z7446 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z958,(R Z5238 u107 107),Z958,Z958⟩,⟨Z1852,(R Z5818 u48 48),Z1852,Z1852⟩,⟨(R u121 Z2953 121),Z6762,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3882,(R Z7748 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4763 u20 20) u76 76) u84 84),Z35,Z35⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5475 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6115,Z2204,Z2204⟩,⟨Z3325,Z6924,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4887 u48 48) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u79 Z1582 79),Z5579,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u79 Z2443 79),(R Z6332 u104 104),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3533,(R Z7147 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5152 u20 20) u84 84),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1753,(R Z5691 u48 48),Z1753,Z1753⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6558 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3739,Z7506,Z3739,Z3739⟩⟩,⟨⟨Z1067,Z5257,Z1067,Z1067⟩,⟨(R Z1894 u38 38),(R Z5849 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3019 57),Z6791,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4133 u20 20) u84 84),(R Z7789 u104 104),(R (R Z4133 u20 20) u84 84),(R (R Z4133 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4806 u48 48) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1384,Z5502,Z1384,Z1384⟩,⟨Z2262,Z6176,Z2262,Z2262⟩,⟨Z3375,(R Z6982 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5071 u20 20) u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1634,(R Z5610 u48 48),Z1634,Z1634⟩,⟨(R u121 Z2538 121),(R Z6384 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,(R Z7217 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5172 u20 20) u48 48) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z5761 u48 48),Z1790,Z1790⟩,⟨Z2744,Z6638,Z2744,Z2744⟩,⟨Z3799,(R Z7557 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5296 u48 48),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),Z5970,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z6842 u28 28),Z3071,Z3071⟩,⟨(R Z4227 u48 48),Z7830,(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4832 u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1461,Z5524,Z1461,Z1461⟩,⟨Z2316,Z6222,Z2316,Z2316⟩,⟨Z3437,Z7061,Z3437,Z3437⟩⟩,⟨⟨Z550,(R (R Z5105 u20 20) u84 84),Z550,Z550⟩,⟨(R u1 Z1666 1),(R Z5636 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u58 58),Z6440,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3621,Z7314,Z3621,Z3621⟩⟩,⟨⟨(R u26 Z884 26),Z5212,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1826,(R Z5790 u107 107),Z1826,Z1826⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6716,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3860,(R Z7625 u104 104),Z3860,Z3860⟩⟩,⟨⟨(R Z1127 u118 118),Z5425,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2105,Z6008,Z2105,Z2105⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6864 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4679,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5450,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨(R Z3234 u64 64),Z6893,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4868 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,(R Z5559 u48 48),Z1553,Z1553⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6294,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3503,(R Z7097 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1735 u38 38),(R Z5675 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u119 Z2646 119),Z6522,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3707,Z7461,Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5242,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1859,Z5826,Z1859,Z1859⟩,⟨(R u121 Z2957 121),Z6772,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7752 u28 28),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4772 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z5480 u107 107),Z1360,Z1360⟩,⟨Z2212,(R Z6130 u28 28),Z2212,Z2212⟩,⟨Z3333,Z6928,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R Z4900 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u79 Z1589 79),Z5586,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2487,Z6352,Z2487,Z2487⟩,⟨Z3547,Z7156,Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u102 Z1757 102),Z5697,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2697 120),Z6580,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3757,Z7518,Z3757,Z3757⟩⟩,⟨⟨(R Z1074 u69 69),Z5271,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1914,Z5859,Z1914,Z1914⟩,⟨(R u57 Z3029 57),(R Z6801 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7803 u104 104),(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4813 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1390,Z5509,Z1390,Z1390⟩,⟨Z2280,Z6192,Z2280,Z2280⟩,⟨Z3384,(R Z7017 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z5090 u20 20) u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1640,(R Z5617 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R (R Z7252 u28 28) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5177 u20 20) u48 48) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5768 u48 48),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u119 Z2761 119),(R Z6656 u104 104),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3806,(R Z7568 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z1104,Z5301,Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z5980,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6846 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4331,Z7849,Z4331,Z4331⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4840 u76 76) u107 107),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1474,Z5528,Z1474,Z1474⟩,⟨Z2321,Z6240,Z2321,Z2321⟩,⟨Z3446,Z7068,Z3446,Z3446⟩⟩,⟨⟨Z557,(R (R Z5109 u20 20) u84 84),Z557,Z557⟩,⟨(R u65 Z1689 65),Z5642,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,(R Z6456 u28 28),Z2589,Z2589⟩,⟨Z3637,(R Z7372 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5216,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,(R (R Z5797 u48 48) u107 107),Z1830,Z1830⟩,⟨(R u57 Z2941 57),Z6732,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3864,Z7671,Z3864,Z3864⟩⟩,⟨⟨(R u7 Z1137 7),Z5430,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6869 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1277 121),Z5465,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,Z6090,Z2183,Z2183⟩,⟨(R u119 Z3257 119),Z6897,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4874 u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1562,Z5565,Z1562,Z1562⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨Z3519,(R Z7128 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R (R Z5133 u20 20) u84 84),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1741,(R Z5680 u48 48),Z1741,Z1741⟩,⟨(R u119 Z2657 119),(R Z6536 u28 28),(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3713,(R Z7469 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z1038,Z5248,Z1038,Z1038⟩,⟨(R Z1866 u104 104),(R Z5838 u48 48),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2961 121),Z6781,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4019 u76 76),(R (R Z7761 u28 28) u104 104),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4777 u48 48) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,(R Z5489 u48 48),Z1369,Z1369⟩,⟨Z2245,Z6144,Z2245,Z2245⟩,⟨Z3351,Z6939,Z3351,Z3351⟩⟩,⟨⟨Z440,(R (R Z5061 u20 20) u84 84),Z440,Z440⟩,⟨(R u79 Z1598 79),(R Z5591 u48 48),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6360,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3563,Z7167,Z3563,Z3563⟩⟩,⟨⟨Z758,(R (R (R Z5161 u20 20) u84 84) u107 107),Z758,Z758⟩,⟨Z1767,Z5703,Z1767,Z1767⟩,⟨(R u120 Z2704 120),Z6596,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3778,(R Z7527 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z1079,Z5276,Z1079,Z1079⟩,⟨(R u102 Z1959 102),Z5868,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z3033 57),Z6811,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4171 u20 20) u84 84),(R Z7810 u104 104),(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4819 u48 48) u76 76),Z141,Z141⟩,⟨Z1427,(R Z5514 u48 48),Z1427,Z1427⟩,⟨(R (R Z2290 u76 76) u107 107),Z6200,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3390,(R Z7043 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5095 u20 20) u48 48) u84 84),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1649,(R Z5623 u107 107),Z1649,Z1649⟩,⟨Z2560,Z6416,Z2560,Z2560⟩,⟨Z3610,(R Z7273 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5182 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5773 u48 48),Z1818,Z1818⟩,⟨(R u62 Z2781 62),(R Z6674 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,(R Z7590 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z1110,Z5309,Z1110,Z1110⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5990 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3107,Z6854,Z3107,Z3107⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4844 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1484,Z5543,Z1484,Z1484⟩,⟨Z2336,Z6252,Z2336,Z2336⟩,⟨Z3452,Z7073,Z3452,Z3452⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z5114 u20 20) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1698 65),Z5652,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u118 118),(R Z6476 u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3645,(R Z7390 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5221,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1834,(R Z5802 u107 107),Z1834,Z1834⟩,⟨(R u57 Z2945 57),(R Z6743 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3874,(R Z7735 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z1182,Z5435,Z1182,Z1182⟩,⟨Z2141,Z6030,Z2141,Z2141⟩,⟨(R u62 Z3182 62),(R Z6876 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1296 26),Z5471,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2188,Z6104,Z2188,Z2188⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨Z387,(R Z4879 u76 76),Z387,Z387⟩,⟨(R Z1574 u15 15),(R Z5571 u48 48),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6323,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3527,(R Z7133 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R (R Z5148 u20 20) u84 84) u107 107),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u102 Z1749 102),Z5686,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2668,(R (R Z6550 u28 28) u104 104),Z2668,Z2668⟩,⟨Z3722,(R Z7480 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z1049,Z5252,Z1049,Z1049⟩,⟨Z1871,(R Z5843 u48 48),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6786,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4047 u76 76),(R Z7777 u104 104),(R Z4047 u76 76),(R Z4047 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4801 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1376,Z5495,Z1376,Z1376⟩,⟨Z2252,Z6156,Z2252,Z2252⟩,⟨Z3357,Z6955,Z3357,Z3357⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5596,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6370,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,Z7198,Z3569,Z3569⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5166 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1782,(R Z5755 u107 107),Z1782,Z1782⟩,⟨Z2719,Z6620,Z2719,Z2719⟩,⟨Z3784,(R Z7547 u104 104),Z3784,Z3784⟩⟩,⟨⟨Z1089,(R Z5285 u48 48),Z1089,Z1089⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5960,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z3048 121),(R Z6829 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4205,(R Z7824 u104 104),Z4205,Z4205⟩⟩⟩,⟨⟨⟨Z163,(R Z4828 u76 76),Z163,Z163⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5519,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2294 u76 76),(R Z6214 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3427,Z7055,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z5100 u20 20) u84 84),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1657 u128 128),Z5631,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2572,Z6428,Z2572,Z2572⟩,⟨Z3615,(R Z7297 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z859,(R (R Z5189 u20 20) u84 84),Z859,Z859⟩,⟨Z1822,Z5778,Z1822,Z1822⟩,⟨(R u120 (R u119 Z2856 119) 120),Z6690,(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,⟨Z3841,(R Z7594 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z1119,Z5421,Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z5998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),Z6859,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4395 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z4859 u76 76) u107 107),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1496,Z5550,Z1496,Z1496⟩,⟨Z2346,Z6262,Z2346,Z2346⟩,⟨Z3469,Z7080,Z3469,Z3469⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5119 u20 20) u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1704 65),Z5666,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u118 118),Z6500,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3661,(R Z7413 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z940 u20 20),(R Z5228 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1838,(R Z5810 u107 107),Z1838,Z1838⟩,⟨(R u121 Z2949 121),(R Z6754 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3878,(R Z7741 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R Z1206 u56 56),Z5439,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2154,Z6040,Z2154,Z2154⟩,⟨(R u126 Z3199 126),Z6885,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4619 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4651 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5447 u48 48),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2162 u58 58),Z6060,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3211,Z6890,Z3211,Z3211⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4864 u76 76),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u126 Z1535 126),(R Z5555 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6276 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3498,Z7091,Z3498,Z3498⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z5125 u20 20) u84 84),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1726,(R Z5672 u107 107),Z1726,Z1726⟩,⟨(R Z2635 u55 55),(R Z6514 u104 104),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3691,(R (R Z7448 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5239,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1853,(R Z5819 u48 48),Z1853,Z1853⟩,⟨(R u121 Z2954 121),Z6764,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3883,(R (R Z7749 u28 28) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,(R Z5476 u107 107),Z1341,Z1341⟩,⟨Z2207,Z6118,Z2207,Z2207⟩,⟨Z3326,Z6925,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4888 u48 48) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1583,Z5580,Z1583,Z1583⟩,⟨(R (R Z2448 u103 103) u107 107),Z6334,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3534,Z7148,Z3534,Z3534⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5153 u20 20) u84 84),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1754,(R Z5692 u48 48),Z1754,Z1754⟩,⟨(R u120 Z2693 120),(R Z6560 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3741,Z7508,Z3741,Z3741⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5268 u107 107),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u102 Z1902 102),(R Z5852 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3020 57),(R Z6796 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4135 u20 20) u84 84),(R Z7798 u104 104),(R (R Z4135 u20 20) u84 84),(R (R Z4135 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4807 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1386,Z5504,Z1386,Z1386⟩,⟨(R Z2264 u48 48),Z6184,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3378,Z6988,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5072 u20 20) u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1635,Z5612,Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z6390,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7238 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5762,Z1791,Z1791⟩,⟨(R Z2745 u55 55),Z6642,(R Z2745 u55 55),(R Z2745 u55 55)⟩,⟨Z3801,(R Z7558 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5297 u48 48),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),Z5972,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3079,(R (R Z6843 u28 28) u104 104),Z3079,Z3079⟩,⟨Z4239,(R Z7835 u104 104),Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4834 u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1469 u30 30),(R Z5525 u48 48),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,Z6224,Z2318,Z2318⟩,⟨Z3441,Z7062,Z3441,Z3441⟩⟩,⟨⟨Z551,(R (R (R Z5106 u20 20) u84 84) u107 107),Z551,Z551⟩,⟨(R u1 Z1668 1),(R Z5637 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2582 u58 58),Z6444,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3632,(R Z7322 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z887 u20 20),(R Z5213 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1827,(R Z5794 u107 107),Z1827,Z1827⟩,⟨(R u57 Z2938 57),(R Z6721 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3861,Z7628,Z3861,Z3861⟩⟩,⟨⟨(R Z1128 u118 118),Z5426,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2115 121),(R Z6010 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6865,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),Z5452,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z6076,Z2173,Z2173⟩,⟨(R (R Z3235 u55 55) u64 64),Z6894,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4869 u48 48) u76 76) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1554,Z5560,Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z6296,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z7112,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5130 u20 20) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1738 u38 38),(R Z5676 u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u119 Z2651 119),Z6524,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3708,(R Z7463 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5243,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1860,Z5827,Z1860,Z1860⟩,⟨(R u121 Z2958 121),(R Z6774 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3983 u76 76),(R (R Z7754 u28 28) u104 104),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4774 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1363 u28 28),(R Z5481 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2215,(R Z6132 u28 28),Z2215,Z2215⟩,⟨Z3337,Z6933,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5058 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u79 Z1591 79),Z5588,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2493,Z6354,Z2493,Z2493⟩,⟨Z3548,(R Z7163 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1758,Z5698,Z1758,Z1758⟩,⟨(R u120 Z2698 120),(R Z6584 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3763,(R Z7522 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5272,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5862,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z3030 57),Z6802,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4159 u20 20) u84 84),Z7806,(R (R Z4159 u20 20) u84 84),(R (R Z4159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4814 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1391,Z5511,Z1391,Z1391⟩,⟨Z2282,(R Z6194 u28 28),Z2282,Z2282⟩,⟨Z3385,Z7020,Z3385,Z3385⟩⟩,⟨⟨Z493,(R (R Z5092 u20 20) u84 84),Z493,Z493⟩,⟨Z1643,(R (R Z5618 u48 48) u107 107),Z1643,Z1643⟩,⟨(R u121 Z2550 121),Z6408,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3595,(R Z7253 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5178 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5769 u48 48),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2764,Z6658,Z2764,Z2764⟩,⟨Z3809,(R Z7578 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z1105,Z5302,Z1105,Z1105⟩,⟨(R (R Z2052 u38 38) u48 48),Z5984,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6849,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4339⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4841 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1476,Z5530,Z1476,Z1476⟩,⟨Z2325,Z6242,Z2325,Z2325⟩,⟨Z3447,Z7069,Z3447,Z3447⟩⟩,⟨⟨Z559,(R (R Z5110 u20 20) u84 84),Z559,Z559⟩,⟨(R u65 Z1692 65),Z5643,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,Z6460,Z2590,Z2590⟩,⟨Z3641,Z7375,Z3641,Z3641⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5217,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,(R (R Z5798 u48 48) u107 107),Z1831,Z1831⟩,⟨(R u57 Z2942 57),Z6733,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3866,(R (R Z7692 u28 28) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z1141 7),Z5431,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6018,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6872,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),(R Z5466 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z6092,Z2185,Z2185⟩,⟨(R Z3260 u128 128),Z6898,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4875 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1564,(R Z5566 u48 48),Z1564,Z1564⟩,⟨Z2413,(R Z6310 u28 28),Z2413,Z2413⟩,⟨Z3521,(R Z7129 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z5134 u20 20) u84 84),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u102 Z1743 102),Z5681,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u119 Z2658 119),(R Z6542 u28 28),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3715,Z7470,Z3715,Z3715⟩⟩,⟨⟨Z1041,(R Z5249 u107 107),Z1041,Z1041⟩,⟨(R Z1867 u104 104),(R Z5839 u48 48),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2962 121),(R Z6783 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4023 u48 48) u76 76),(R Z7763 u28 28),(R (R Z4023 u48 48) u76 76),(R (R Z4023 u48 48) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4780 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1370,(R Z5490 u48 48),Z1370,Z1370⟩,⟨Z2246,(R Z6150 u104 104),Z2246,Z2246⟩,⟨Z3352,Z6942,Z3352,Z3352⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z5063 u20 20) u84 84),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1601 u87 87),Z5592,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6362 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3564,Z7168,Z3564,Z3564⟩⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1768,Z5707,Z1768,Z1768⟩,⟨Z2706,Z6608,Z2706,Z2706⟩,⟨Z3780,Z7539,Z3780,Z3780⟩⟩,⟨⟨Z1082,(R (R Z5278 u48 48) u107 107),Z1082,Z1082⟩,⟨(R u102 Z1968 102),Z5871,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3034 57),(R Z6813 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4175 u20 20) u84 84),Z7813,(R (R Z4175 u20 20) u84 84),(R (R Z4175 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z156,(R Z4820 u76 76),Z156,Z156⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5515,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6208,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3422,(R Z7048 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z5096 u20 20) u84 84),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1654 u128 128),(R Z5624 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2564,Z6420,Z2564,Z2564⟩,⟨Z3611,Z7276,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5185 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z5774,Z1819,Z1819⟩,⟨(R u62 Z2790 62),(R Z6678 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,(R Z7591 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z1113,Z5312,Z1113,Z1113⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R Z5992 u28 28),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨Z3117,Z6856,Z3117,Z3117⟩,Z4383⟩⟩,⟨⟨⟨Z247,(R Z4845 u76 76),Z247,Z247⟩,⟨Z1487,(R Z5544 u48 48),Z1487,Z1487⟩,⟨Z2342,(R Z6254 u28 28),Z2342,Z2342⟩,⟨Z3454,Z7075,Z3454,Z3454⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z5115 u20 20) u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1700 65),(R Z5663 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u118 118),Z6484,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3647,Z7392,Z3647,Z3647⟩⟩,⟨⟨Z917,Z5222,Z917,Z917⟩,⟨Z1835,(R Z5803 u107 107),Z1835,Z1835⟩,⟨(R u57 Z2946 57),Z6744,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3875,(R (R Z7736 u28 28) u104 104),Z3875,Z3875⟩⟩,⟨⟨(R Z1203 u20 20),(R Z5436 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2143,Z6032,Z2143,Z2143⟩,⟨(R u62 Z3191 62),Z6879,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5472,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2194,Z6108,Z2194,Z2194⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4883 u48 48) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1578 u15 15),Z5573,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2430,Z6324,Z2430,Z2430⟩,⟨Z3528,(R Z7134 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5149 u20 20) u84 84),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u102 Z1750 102),(R Z5687 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2669,(R (R Z6552 u28 28) u104 104),Z2669,Z2669⟩,⟨Z3729,(R Z7481 u104 104),Z3729,Z3729⟩⟩,⟨⟨Z1054,Z5253,Z1054,Z1054⟩,⟨Z1885,(R Z5845 u48 48),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6788 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4121 u20 20) u84 84),Z7778,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4803 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1377,Z5497,Z1377,Z1377⟩,⟨Z2256,Z6158,Z2256,Z2256⟩,⟨Z3359,(R Z6961 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z5067 u20 20) u84 84),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5597,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6374,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,Z7200,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),(R (R Z5168 u20 20) u84 84),(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z1787,(R Z5757 u107 107),Z1787,Z1787⟩,⟨(R Z2740 u55 55),Z6632,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3786,Z7548,Z3786,Z3786⟩⟩,⟨⟨Z1092,Z5290,Z1092,Z1092⟩,⟨(R (R u102 Z1975 102) u118 118),Z5962,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3055 121),(R Z6839 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4215,(R Z7825 u104 104),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4829 u76 76) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5520,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2295,(R Z6216 u104 104),Z2295,Z2295⟩,⟨Z3428,Z7057,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5101 u20 20) u84 84),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R Z1658 u128 128),(R Z5632 u48 48),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2573,(R Z6430 u104 104),Z2573,Z2573⟩,⟨Z3616,Z7298,Z3616,Z3616⟩⟩,⟨⟨Z864,(R (R Z5192 u20 20) u84 84),Z864,Z864⟩,⟨Z1823,Z5785,Z1823,Z1823⟩,⟨(R u119 Z2862 119),Z6704,(R u119 Z2862 119),(R u119 Z2862 119)⟩,⟨Z3854,(R Z7595 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R Z1124 u118 118),(R Z5422 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2095 57),Z6000,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u128 128),Z6860,(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4399⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4860 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1497,(R Z5551 u107 107),Z1497,Z1497⟩,⟨Z2347,Z6266,Z2347,Z2347⟩,⟨Z3471,(R Z7085 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z5120 u20 20) u48 48) u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1706,Z5667,Z1706,Z1706⟩,⟨Z2613,Z6506,Z2613,Z2613⟩,⟨Z3663,(R Z7424 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z941 u20 20),Z5231,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1846,(R Z5812 u107 107),Z1846,Z1846⟩,⟨(R u121 Z2950 121),Z6757,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3879,(R (R Z7743 u28 28) u104 104),Z3879,Z3879⟩⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z5441,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2157 u58 58),Z6042,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3205 126),Z6886,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4623 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32862 ok32862)
