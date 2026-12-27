import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112159514787892) (lf 882806691967041556) (lf 57349)) (node (lf 58827831861283) (lf 7114063912) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695949) (lf 981894675969933370) (lf 1695949) (lf 1695949)) (node (lf 2007253) (lf 1103466581033435156) (lf 2007253) (lf 2007253))) (node (node (lf 1663115) (lf 1008918476045942860) (lf 1071961177267748926) (lf 1663115)) (node (lf 97318457409680) (lf 918828887084318764) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 1008926169741606976) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 1130511269750145062) (lf 3326211) (lf 3326211))) (node (node (lf 116558434312338) (lf 83571339755544) (lf 116558434312338) (lf 116558434312338)) (node (lf 1597507) (lf 7114014772) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 9150566957436944203852) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 1103503967650562116) (lf 3440955) (lf 3440955))) (node (node (lf 794641) (lf 954846692342661144) (lf 794641) (lf 794641)) (node (lf 48933166964745) (lf 100064014319670) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 1035953267077333092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3285391) (lf 101164197412872) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 4295442443) (lf 891813891624452122) (lf 1335435)) (node (lf 59926672416805) (lf 112157300195368) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107586627) (lf 1008922871206674490) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 1130525562193559572) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433745) (lf 1008926169741606919) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 900814490588217388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675162) (lf 136347495776320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 1130507971483648042) (lf 3244303) (lf 3244303))) (node (node (lf 5972893717) (lf 1035911484024455192) (lf 5972893717) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 1026930672914726964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 8265123246295321624660) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211591) (lf 134703731245130) (lf 3211591) (lf 3211591))) (node (node (lf 12013854883) (lf 94562295316520) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 8486403093894271664182) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 1130480481410842632) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 666609716570521612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 9329164346) (lf 7453277329477995986980) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 123152416636968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 125351439925306) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 1130525562596212762) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 1035953265466703883) (lf 9731940489) (lf 9731940489)) (node (lf 12416630936) (lf 981879285223211052) (lf 12416630936) (lf 12416630936)) (node (lf 14832853205) (lf 954873080621727816) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 138000521166896) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 1026904284635545624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377215173) (lf 1035944469373550644) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 9150621005030519259220) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 7305541231908302716936) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565667) (lf 123151745187880) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551661581) (lf 9150539923744552026166) (lf 59928551661581) (lf 59928551661581)) (node (lf 974947) (lf 1130512367248523272) (lf 974947) (lf 974947)) (node (lf 83567178874891) (lf 738667311682322444) (lf 83567178874891) (lf 83567178874891)))) (node (node (node (lf 79791760605864921497911300) (lf 8456241159) (lf 1071957877524906022) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 900814488306352172) (lf 16040468655) (lf 16040468655)) (node (lf 2023647) (lf 1117002666804314176) (lf 2023647) (lf 2023647)) (node (lf 69826975227999) (lf 1103492970386636836) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1466515) (lf 8456585227) (lf 1466515) (lf 1466515)) (node (lf 69823350956091) (lf 100059853537332) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070879) (lf 9150620998433449492552) (lf 14967070879) (lf 14967070879)) (node (lf 3211569) (lf 138004682702958) (lf 3211569) (lf 3211569))) (node (node (lf 778271) (lf 8412616101106624823320) (lf 778271) (lf 778271)) (node (lf 12027736542807803314182) (lf 1117018059967332404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500754985) (lf 1035947769519194202) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391845) (lf 8781388844198808289288) (lf 3391845) (lf 3391845))) (node (node (lf 126455515504802) (lf 4295442472) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449731147) (lf 9150620988537844842550) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1130496974353940492) (lf 2023651) (lf 2023651)) (node (lf 119856096297000) (lf 828747003763834900) (lf 119856096297000) (lf 119856096297000))))) (node (node (node (node (lf 548869) (lf 125353654517812) (lf 855765298966937620) (lf 548869)) (node (lf 90068884532267569981440010) (lf 954873077803057192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679561) (lf 109958276907066) (lf 1679561) (lf 1679561)) (node (lf 8121147447) (lf 1130496974890811412) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552835717) (lf 112157300195339) (lf 1071964475802632260) (lf 112711552835717)) (node (lf 3557187603) (lf 918828887084367916) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905995) (lf 119855223881792) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 1130514568285077542) (lf 3383707) (lf 3383707))) (node (node (lf 12282175635) (lf 7527046284777389129752) (lf 12282175635) (lf 12282175635)) (node (lf 5033746499) (lf 112155286831156) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1008918473831350348) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 1103512763743715396) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207314849808) (lf 8486511163792654336024) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729259970569) (lf 981884780365217846) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 126452293779558) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 999873891047030792) (lf 3359091) (lf 3359091)))) (node (node (node (lf 873787397950750852) (lf 116557561364538) (lf 891797394520850458) (lf 873787397950750852)) (node (lf 97318390292621) (lf 1035944469373550632) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1008926169741606970) (lf 14698586323) (lf 14698586323)) (node (lf 140754200477940) (lf 1130534358286712852) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1695883) (lf 1035947770391609434) (lf 1695883) (lf 1695883)) (node (lf 12416639155) (lf 8265060173910305767468) (lf 12416639155) (lf 12416639155)) (node (lf 1810525) (lf 8043699260418551283784) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 138000118513706) (lf 3490073) (lf 3490073))) (node (node (lf 10268876937) (lf 7527091320773662916632) (lf 10268876937) (lf 10268876937)) (node (lf 55531042054213) (lf 109959619084340) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 9150566961834990714964) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 16442523736) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 1026915279751708712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 7822338321638029361206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 1130493675550572552) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441021) (lf 6051225687487578062860) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221601413) (lf 116553870213131) (lf 1071946878650482724) (lf 13221601413)) (node (lf 3288719399) (lf 125351439925288) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 1117019159478976570) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056413) (lf 1103473179177041956) (lf 2056413) (lf 2056413))) (node (node (lf 1187977) (lf 1117018059967332363) (lf 1187977) (lf 1187977)) (node (lf 136351858475160) (lf 1008900882987483180) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832804045) (lf 9150566955237920948296) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1130534360165761072) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 900803493190172696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 1008926169741606964) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 1117009264277127252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211609) (lf 7010429355525432049672) (lf 3211609) (lf 3211609))) (node (node (lf 1026915284114751620) (lf 8456142888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285601103884) (lf 8486484158687564480566) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1007699) (lf 1130525561388253192) (lf 1007699) (lf 1007699)) (node (lf 1035911486507892760) (lf 8191120057635816423436) (lf 1035911486507892760) (lf 1035911486507892760)))) (node (node (node (lf 900803498022609028) (lf 918844280247222283) (lf 855785095679164458) (lf 900803498022609028)) (node (lf 12819226791) (lf 1008900880973856812) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 1008918473160097856) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 134701181108260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677893651) (lf 83566373699608) (lf 1677893651) (lf 1677893651)) (node (lf 69823216705591) (lf 981884780365135924) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338137) (lf 1117002667207360584) (lf 6510338137) (lf 6510338137)) (node (lf 3375413) (lf 1130514569895690302) (lf 3375413) (lf 3375413))) (node (node (lf 1302683) (lf 900803496814116888) (lf 1302683) (lf 1302683)) (node (lf 13490512067) (lf 136347495776308) (lf 13490512067) (lf 13490512067)) (node (lf 57731139051561) (lf 8486529217773582450784) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539301) (lf 7010510420318724866056) (lf 3539301) (lf 3539301))) (node (node (lf 26940786663461) (lf 123151745237032) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695947) (lf 109955995140154) (lf 1695947) (lf 1695947)) (node (lf 2056371) (lf 138001058463756) (lf 2056371) (lf 2056371)) (node (lf 9329000488) (lf 7453178241490100633620) (lf 9329000488) (lf 9329000488))))) (node (node (node (node (lf 548883) (lf 136348770959412) (lf 1071938082557460500) (lf 548883)) (node (lf 94569476931722) (lf 1035937872303685672) (lf 94569476931722) (lf 94569476931722)) (node (lf 1679505) (lf 981896874993221690) (lf 1679505) (lf 1679505)) (node (lf 16712130791) (lf 1103486372243030036) (lf 16712130791) (lf 16712130791))) (node (node (lf 918828891648401546) (lf 1008922874092453972) (lf 12348883032) (lf 918828891648401546)) (node (lf 100067571941522) (lf 1026915279751872556) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357961290) (lf 1117015860944044096) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260681) (lf 134701315325990) (lf 3260681) (lf 3260681))) (node (node (lf 1499289) (lf 83566776451096) (lf 1499289) (lf 1499289)) (node (lf 13356277955) (lf 125351036977204) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 1026932872340865100) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 138001997561926) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 9150611964845915668504) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 100062672191542) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 137999045009434) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 6124985642184786214924) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483101701) (lf 125353654517818) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 103915728511141) (lf 1008926169741606952) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 1117012562409111610) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 1130500273828397082) (lf 2056315) (lf 2056315))) (node (node (lf 927837191354318986) (lf 119856096591962) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 761947) (lf 918844282260521032) (lf 761947) (lf 761947)) (node (lf 3490077) (lf 1130534359763107882) (lf 3490077) (lf 3490077))) (node (node (lf 101165338624136) (lf 8412535036313332006936) (lf 101165338624136) (lf 101165338624136)) (node (lf 112713432342723) (lf 1026932871938015284) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427989127207) (lf 1008922871877861460) (lf 65427989127207) (lf 65427989127207)) (node (lf 3293515) (lf 138003608305758) (lf 3293515) (lf 3293515))) (node (node (lf 29140078338083) (lf 94566456066088) (lf 29140078338083) (lf 29140078338083)) (node (lf 8043708269824413548682) (lf 918834386655871030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 1103478674856214536) (lf 16040911023) (lf 16040911023)) (node (lf 3359103) (lf 7010456379322219577356) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7231862348606289805445) (lf 123151745286155) (lf 792724800862027814) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 1117019159478976552) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364932) (lf 136347898544186) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105533) (lf 1103478676735262756) (lf 2105533) (lf 2105533))) (node (node (lf 5570207763) (lf 126450951569419) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 1026915281496997932) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 1008916274808094792) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 134703463465030) (lf 3244331) (lf 3244331))) (node (node (lf 1812111373) (lf 1008889885857677336) (lf 1812111373) (lf 1812111373)) (node (lf 7822338331541218279556) (lf 1117012562409111604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 9150593986731289870426) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 7305604282303086018568) (lf 3440987) (lf 3440987))) (node (node (lf 56628540153895) (lf 918834384642424872) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906480325) (lf 8486511180285328752694) (lf 15906480325) (lf 15906480325)) (node (lf 679987) (lf 1103463281961631756) (lf 679987) (lf 679987)) (node (lf 94567328481320) (lf 882806691430170636) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1138699) (lf 1035937872303685643) (lf 909820590197129258) (lf 1138699)) (node (lf 1450033) (lf 94566456131628) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 112158642372672) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105593) (lf 1103475378334548006) (lf 2105593) (lf 2105593))) (node (node (lf 5704458261) (lf 918817891967893528) (lf 5704458261) (lf 5704458261)) (node (lf 105015575691422) (lf 1116992771199516724) (lf 105015575691422) (lf 105015575691422)) (node (lf 17248821471) (lf 8486457149184428113996) (lf 17248821471) (lf 17248821471)) (node (lf 3506485) (lf 1130525565012131902) (lf 3506485) (lf 3506485))) (node (node (lf 1826975) (lf 8412634115505134338072) (lf 1826975) (lf 1826975)) (node (lf 15503777987) (lf 900819985864540214) (lf 15503777987) (lf 15503777987)) (node (lf 61030211084363) (lf 1035951066711900256) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 7305676339897124077576) (lf 3359083) (lf 3359083))) (node (node (lf 57727649128487) (lf 136347495383080) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 123151745286202) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056518695862450) (lf 1130512367516958732) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1026915282369413164) (lf 738671708655091732) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1204357) (lf 918834388870463542) (lf 8191120065332397817882) (lf 1204357)) (node (lf 26941055131661) (lf 954875276826345512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008919579920498832) (lf 112157300195386) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16577781943) (lf 1130512368053829652) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 116555346771979) (lf 111057654448202) (lf 647215)) (node (lf 1387172460461588500) (lf 7822320301741961707564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610379350171) (lf 1117018059967332416) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 1103478677137915946) (lf 3195149) (lf 3195149))) (node (node (lf 1499295) (lf 954846689523826712) (lf 1499295) (lf 1499295)) (node (lf 13624729795) (lf 8456241204) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1035940072937799756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 1103512763877933126) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 1116976278525526040) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 7822320307239519846454) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 138002266234954) (lf 1941709) (lf 1941709)) (node (lf 3473785) (lf 7010429357724455305228) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 7114014731) (lf 6494019616045590200356) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 1117012562409111592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 123152416636986) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 1130511268944838682) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 1117015860944044043) (lf 3288473613) (lf 3288473613)) (node (lf 12282388647) (lf 954857686116761644) (lf 12282388647) (lf 12282388647)) (node (lf 6241820749) (lf 8412670170690432434248) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 1103489672657010736) (lf 3277089) (lf 3277089))) (node (node (lf 3959644179) (lf 918817891968040984) (lf 3959644179) (lf 3959644179)) (node (lf 125907840311491) (lf 112158642372660) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 1026937270387376212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 5460866824533992112136) (lf 3490125) (lf 3490125))) (node (node (lf 29139809902597) (lf 109955995041832) (lf 29139809902597) (lf 29139809902597)) (node (lf 981897982089117834) (lf 8265096208204882935862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941681) (lf 1130507969201946632) (lf 1941681) (lf 1941681)) (node (lf 3473791) (lf 828752500785184780) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122313) (lf 126453166161984) (lf 909828290939273254) (lf 1122313)) (node (lf 7449600047) (lf 136347898544168) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653250196) (lf 1008916274136809536) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1941725) (lf 1130507971080994852) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 126452293746699) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 1116987273641803820) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 1026930673317609544) (lf 15101321435) (lf 15101321435)) (node (lf 3440941) (lf 16845832280) (lf 3440941) (lf 3440941))) (node (node (lf 1279072873453092876) (lf 83571339952152) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412670172896167501956) (lf 123152416636980) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 9150612001129799385178) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 6493992579054663139336) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952352403462) (lf 1035927976698888232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 1026920777712959542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 1130493675819008012) (lf 2007267) (lf 2007267)) (node (lf 9328656424) (lf 6051225691885624573972) (lf 9328656424) (lf 9328656424)))) (node (node (node (lf 614411) (lf 109959619084299) (lf 891817192172601406) (lf 614411)) (node (lf 11215908654132681342992) (lf 8264961094718503436332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 1035944469373550656) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 134702523793446) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235091) (lf 1026904284635398168) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015575691422) (lf 116553870164020) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 8265123241897275113548) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 1103490773510832196) (lf 3424567) (lf 3424567))) (node (node (lf 794655) (lf 8412670144302153367576) (lf 794655) (lf 794655)) (node (lf 48933166964805) (lf 1026920777309962294) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 123153758896224) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539307) (lf 792708308187611144) (lf 3539307) (lf 3539307))) (node (node (lf 57727112224777) (lf 119852807749672) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 136347495432250) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 134699570495500) (lf 958549) (lf 958549)) (node (lf 9328607284) (lf 8191120062033862934548) (lf 9328607284) (lf 9328607284)))))) (node (node (node (node (node (lf 90117) (lf 116557561364532) (lf 909828289731313684) (lf 90117)) (node (lf 90067113590792198824411146) (lf 136347495432232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695945) (lf 1008916274136809530) (lf 1695945) (lf 1695945)) (node (lf 2023543) (lf 1130488178797658132) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1026932874555457612) (lf 909834889216999492) (lf 1155085)) (node (lf 1466419) (lf 981879282807029804) (lf 1466419) (lf 1466419)) (node (lf 52233044189259) (lf 1026940568519524416) (lf 52233044189259) (lf 52233044189259)) (node (lf 3449251) (lf 1103490771497566246) (lf 3449251) (lf 3449251))) (node (node (lf 954846693886673028) (lf 774702702281457688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4765294659) (lf 136347495383092) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 981896877409255500) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 1130525565414785092) (lf 3473723) (lf 3473723))) (node (node (lf 794689) (lf 9150566928849641881624) (lf 794689) (lf 794689)) (node (lf 57729259986953) (lf 900819985864589366) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 1117018059967381604) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3309935) (lf 1071957875511640072) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335443) (lf 9328656442) (lf 101165405241370) (lf 1335443)) (node (lf 11068532859376786292772) (lf 1117004865827602472) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586579) (lf 116555346772026) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 134700107366420) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695889) (lf 1008926172627337306) (lf 1695889) (lf 1695889)) (node (lf 1396180759832092722) (lf 9150485875051465343020) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 9224371956933029609626) (lf 8456585280) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 1130511270018580522) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 1116976278525083672) (lf 48929945329673) (lf 48929945329673)) (node (lf 1613893) (lf 1035937872303685684) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 8412697198885266473044) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 138002266128458) (lf 3227975) (lf 3227975))) (node (node (lf 15235080355) (lf 918828887084204072) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 900819988146356278) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1103463281693196296) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 8191020978444014092300) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221568645) (lf 109960491499584) (lf 792723701350400036) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 1117015860944044072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995510293) (lf 1117018059967332410) (lf 51132995510293) (lf 51132995510293)) (node (lf 1711434936395595868) (lf 134700510019610) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456909) (lf 1035953267949748324) (lf 11879456909) (lf 11879456909)) (node (lf 16644513974) (lf 8412724198492798189612) (lf 16644513974) (lf 16644513974)) (node (lf 14832853197) (lf 8265123239698251857992) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 1103503966308384816) (lf 3211559) (lf 3211559))) (node (node (lf 86871821664394) (lf 83569997725720) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853765) (lf 116555346772020) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 1035944470984310868) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490133) (lf 5682263782215928414216) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565637) (lf 125351036878888) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285601153092) (lf 954863185017077814) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 974931) (lf 1130514566271811592) (lf 974931) (lf 974931)) (node (lf 900803497686532120) (lf 828753600296828940) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 79791760605869319544422404) (lf 8456241163) (lf 855775195645329446) (lf 79791760605869319544422404)) (node (lf 11745452199) (lf 918828887084269612) (lf 11745452199) (lf 11745452199)) (node (lf 2023623) (lf 109959619084352) (lf 2023623) (lf 2023623)) (node (lf 69826975227967) (lf 1130514568150859812) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1728659) (lf 9329164394) (lf 1728659) (lf 1728659)) (node (lf 69823350956087) (lf 900819985864507444) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 1035937873914544200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 1103489673596534846) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 8486403077401597247512) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 125352782102580) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273269289) (lf 1117012562409242714) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424613) (lf 6272640657369000624136) (lf 3424613) (lf 3424613))) (node (node (lf 126456052375714) (lf 109955995090984) (lf 126456052375714) (lf 126456052375714)) (node (lf 6375989319) (lf 1035927978309894198) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1103478675124649996) (lf 2023603) (lf 2023603)) (node (lf 125353654517800) (lf 7010456383720266088468) (lf 125353654517800) (lf 125353654517800))))) (node (node (node (node (lf 286731) (lf 126450682724363) (lf 882786896731209748) (lf 286731)) (node (lf 783720904639398026) (lf 981894675969933352) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758963857) (lf 1117002666804314170) (lf 13758963857) (lf 13758963857)) (node (lf 8523800679) (lf 1103478675661520916) (lf 8523800679) (lf 8523800679))) (node (node (lf 774698310208405636) (lf 1117004867103031372) (lf 108864000032838) (lf 774698310208405636)) (node (lf 3959873587) (lf 954857684640202796) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 1026943867054456896) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 134701315194918) (lf 3178761) (lf 3178761))) (node (node (lf 1253523) (lf 7822194189957278826520) (lf 1253523) (lf 1253523)) (node (lf 5570617411) (lf 116553870213172) (lf 5570617411) (lf 5570617411)) (node (lf 59930430972003) (lf 9150593979034708475980) (lf 59930430972003) (lf 59930430972003)) (node (lf 3277119) (lf 1130534361507938372) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 1008889886529028120) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1008906378532094006) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742821) (lf 1117019159881777254) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 1071931485487693832) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 119856096297018) (lf 909811793030365210) (lf 1089541)) (node (lf 103915460059301) (lf 116555346772008) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 1026940568519524410) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 1130493676758532122) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1433759) (lf 119853881704459) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 8412634126500250615852) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 8265060189303468556360) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 1130525563669954602) (lf 3195163) (lf 3195163))) (node (node (lf 12416393365) (lf 7822239225953552613400) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 954875276826345524) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273482279) (lf 981901275455766612) (lf 57731273482279) (lf 57731273482279)) (node (lf 3457353) (lf 16845176920) (lf 3457353) (lf 3457353))) (node (node (lf 1351717) (lf 1035922479140667432) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 8043699250522946633782) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538449985582) (lf 1103473177297993736) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473789) (lf 6125012663782550487052) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074183301) (lf 116557561364544) (lf 828755801064947750) (lf 11074183301)) (node (lf 4228259887) (lf 1117018059967332392) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 126452293746746) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056381) (lf 1130494776941264932) (lf 2056381) (lf 2056381))) (node (node (lf 1450129) (lf 1117018061242564708) (lf 1450129) (lf 1450129)) (node (lf 16644513944) (lf 8486529189186280128556) (lf 16644513944) (lf 16644513944)) (node (lf 1826911) (lf 981894678385999944) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 134702926594110) (lf 3326247) (lf 3326247))) (node (node (lf 221205) (lf 918817891968090136) (lf 221205) (lf 221205)) (node (lf 125907840311429) (lf 1026940568519524404) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 8412724223781565628506) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 7453151213295266594824) (lf 3277145) (lf 3277145))) (node (node (lf 125355399856260) (lf 100059450884136) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980293) (lf 9150566945342316298294) (lf 13758980293) (lf 13758980293)) (node (lf 1007667) (lf 134699302060040) (lf 1007667) (lf 1007667)) (node (lf 83572212711448) (lf 765688909446594572) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 109960827576452) (lf 981894679258415176) (lf 882806693443436586) (lf 109960827576452)) (node (lf 16040452263) (lf 1026915279751774252) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 1026932871938015296) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529086) (lf 137999715991588) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3556941843) (lf 83566776352792) (lf 3556941843) (lf 3556941843)) (node (lf 96114251527134608856825886) (lf 1008906378532012084) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510321753) (lf 8043735291414593568844) (lf 6510321753) (lf 6510321753)) (node (lf 3391797) (lf 134702925807678) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 7822338305145354944536) (lf 12819095707) (lf 12819095707)) (node (lf 127007083520195) (lf 8456585268) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500509225) (lf 1026943867457142880) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457383) (lf 747672311913824264) (lf 3457383) (lf 3457383))) (node (node (lf 22542605918217) (lf 125351036928040) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695943) (lf 112155286831162) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 1130507969470382092) (lf 1859795) (lf 1859795)) (node (lf 136348770959400) (lf 693635712381304852) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 548899) (lf 9329164340) (lf 738675007189975066) (lf 548899)) (node (lf 95668988559498) (lf 109958276907048) (lf 95668988559498) (lf 95668988559498)) (node (lf 1843401) (lf 1008918473160097850) (lf 1843401) (lf 1843401)) (node (lf 2040055) (lf 1130507970007253012) (lf 2040055) (lf 2040055))) (node (node (lf 918828891447050372) (lf 1026937272601968724) (lf 122058139566174) (lf 918828891447050372)) (node (lf 1387172460461703204) (lf 94565114052652) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357961242) (lf 123153758814272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 137999850209318) (lf 3293449) (lf 3293449))) (node (node (lf 12282224787) (lf 83567179104280) (lf 12282224787) (lf 12282224787)) (node (lf 13624713411) (lf 126450682822708) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 9150611993433217990732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 1130525565549002822) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 1026904286380720152) (lf 3422904355) (lf 3422904355)) (node (lf 13490512009) (lf 1116992771199598646) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 137999716098084) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 6272559594774731063308) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 126450682773515) (lf 828753601907441700) (lf 4630585349)) (node (lf 97318390243469) (lf 1026940568519524392) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 119855223881786) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 138001058578458) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 1035951066443415563) (lf 1187857) (lf 1187857)) (node (lf 16577405111) (lf 918828890439909420) (lf 16577405111) (lf 16577405111)) (node (lf 6510321749) (lf 9150503904843137646664) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 134702523875376) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 819738702179123224) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 1035940071326974004) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 9150593983432754987092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391821) (lf 1130534363252768862) (lf 3391821) (lf 3391821))) (node (node (lf 55528894275619) (lf 100059182432296) (lf 55528894275619) (lf 55528894275619)) (node (lf 927853687049044106) (lf 9150503894947532996662) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130500272620437512) (lf 131407076245678) (lf 131407076245678)) (node (lf 3383707) (lf 7305604284502109274124) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 123154631229504) (lf 855785095410728998) (lf 73735)) (node (lf 7449468971) (lf 126452293746728) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 918844280247222336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007277) (lf 1130500274499485732) (lf 2007277) (lf 2007277))) (node (node (lf 3422773267) (lf 126453166194790) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957909034) (lf 1035922479409578028) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658228184424664121374) (lf 9150593976835685220424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 138001998348358) (lf 3260715) (lf 3260715))) (node (node (lf 6241345549) (lf 1026904284635594776) (lf 6241345549) (lf 6241345549)) (node (lf 8412634141899923931268) (lf 119855223881780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 1008926171754922074) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 693629116385280008) (lf 3490139) (lf 3490139))) (node (node (lf 88858040197222780681601030) (lf 954863182198259752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758931085) (lf 1008906379203444790) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 1130484879725854732) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 9328558120) (lf 891813890684928012) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 106507) (lf 1035937874786959432) (lf 855785096081817648) (lf 106507)) (node (lf 35737416605737) (lf 819749694074175532) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769417) (lf 981901273039798336) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 1130496976098770982) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801155093) (lf 954846689523728408) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819284142) (lf 100064014286900) (lf 12819284142) (lf 12819284142)) (node (lf 140752589668572) (lf 954875278302806092) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 134702925938750) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 9150503878454858579992) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 954863182198292534) (lf 15503843527) (lf 15503843527)) (node (lf 61030211084331) (lf 9150621011627589025888) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391851) (lf 828759097586614280) (lf 3391851) (lf 3391851))) (node (node (lf 57727112241161) (lf 8456192040) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 125351036977210) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 1130514566540247052) (lf 2007157) (lf 2007157)) (node (lf 94565113888779) (lf 828753600833699860) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1335429) (lf 1116992772475125814) (lf 792718202718519322) (lf 1335429)) (node (lf 59926672416811) (lf 1008918473160097832) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 1117004865827602490) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 1103492969312894996) (lf 2023607) (lf 2023607))) (node (node (lf 81605370723245044590002182) (lf 116557561544788) (lf 122052770775128) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 8265042159511796252716) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 125352782102592) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 1130500274902138922) (lf 3244301) (lf 3244301))) (node (node (lf 100066162573458) (lf 981868287690702872) (lf 100066162573458) (lf 100066162573458)) (node (lf 15235342531) (lf 918844280247222324) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304034852) (lf 1117004865827848268) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 1130534361642156102) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 1116976278928293912) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 8043681236124437119030) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941677) (lf 138003608412254) (lf 1941677) (lf 1941677)) (node (lf 3506553) (lf 7231790286609372577804) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630814725) (lf 9329000506) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 119855223881768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972369429) (lf 1117015860944044090) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 1130512368456482842) (lf 2056411) (lf 2056411))) (node (node (lf 139273) (lf 1117015862219309152) (lf 139273) (lf 139273)) (node (lf 12819292327) (lf 9150539918246993887276) (lf 12819292327) (lf 12819292327)) (node (lf 761941) (lf 8486457146985404858440) (lf 761941) (lf 761941)) (node (lf 3178789) (lf 1130512369932877872) (lf 3178789) (lf 3178789))) (node (node (lf 6107127827) (lf 954846689523875864) (lf 6107127827) (lf 6107127827)) (node (lf 125908377182403) (lf 981901273039798324) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 9150611997831264501844) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342675) (lf 5682227753418909384712) (lf 3342675) (lf 3342675))) (node (node (lf 55528894308389) (lf 112155286732840) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 8412670160794827784246) (lf 1679437) (lf 1679437)) (node (lf 2105521) (lf 1103489669972656136) (lf 2105521) (lf 2105521)) (node (lf 3506559) (lf 7010501415318493364236) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40134926082057) (lf 9329000512) (lf 101166210547750) (lf 40134926082057)) (node (lf 11879702699) (lf 819749693805723692) (lf 11879702699) (lf 11879702699)) (node (lf 1827027) (lf 1026930672914726976) (lf 1827027) (lf 1827027)) (node (lf 1941693) (lf 1103489671851704356) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 126453166358630) (lf 12013707411) (lf 12013707411)) (node (lf 1548460) (lf 94566456573996) (lf 1548460) (lf 1548460)) (node (lf 15101321423) (lf 9150611991234194735176) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 138003608961118) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 7527172385566955733016) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1117015860944044084) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1026940570264436826) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490145) (lf 828752500516749320) (lf 3490145) (lf 3490145))) (node (node (lf 127005875298467) (lf 100062672109608) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 9150611981338590085174) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1103473177566429196) (lf 2007251) (lf 2007251)) (node (lf 109960491499560) (lf 6125012668180596998164) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 1155211) (lf 109960491941960) (lf 909831590682116158) (lf 1155211)) (node (lf 11215908654132681310224) (lf 8412535047308448284716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691792317210304249880) (lf 116555346772032) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227907) (lf 138001058676774) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235077) (lf 1035911484024356888) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015575691422) (lf 119852807700532) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 8412697194487219961932) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 1130512371275055172) (lf 3522871) (lf 3522871))) (node (node (lf 532505) (lf 8486457120597125791768) (lf 532505) (lf 532505)) (node (lf 57729259987013) (lf 1035927976698921014) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801067) (lf 1117015861346893920) (lf 61030076801067) (lf 61030076801067)) (node (lf 3162479) (lf 855785093397463048) (lf 3162479) (lf 3162479))) (node (node (lf 57727649128457) (lf 123151745286184) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 8456241210) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 137998105378828) (lf 958517) (lf 958517)) (node (lf 4295393291) (lf 828759098391920660) (lf 4295393291) (lf 4295393291)))))) (node (node (node (node (node (lf 155653) (lf 119856096297012) (lf 101165002588180) (lf 155653)) (node (lf 90068884478223274941366282) (lf 8456241192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843407) (lf 1026930672914726970) (lf 1843407) (lf 1843407)) (node (lf 8523817079) (lf 1103472078591655956) (lf 8523817079) (lf 8523817079))) (node (node (lf 5167751181) (lf 1035940071326973963) (lf 107764488273988) (lf 5167751181)) (node (lf 3691421747) (lf 1008900880973905964) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 119853881704512) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 1130512369261789222) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 774702703086764056) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033730115) (lf 8456192052) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 8412724216084984234060) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 134703328591940) (lf 3506491) (lf 3506491))) (node (node (lf 4362280977) (lf 981868290106933272) (lf 4362280977) (lf 4362280977)) (node (lf 57730333745221) (lf 918834384642506806) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288167125515646877738) (lf 125352782151780) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342703) (lf 855758702970912776) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597587) (lf 109960491499578) (lf 101165405372442) (lf 1597587)) (node (lf 11068532859376786243596) (lf 1008922871206674472) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12470404363979179180050) (lf 1117009263874179130) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1693419988264583256) (lf 137998642249748) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 1026940571136852058) (lf 1302667) (lf 1302667)) (node (lf 1396180759362289702) (lf 900814491930394668) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224362949183415074970) (lf 136347898544192) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 1130512369530224682) (lf 3293455) (lf 3293455))) (node (node (lf 5972893705) (lf 83571339853848) (lf 5972893705) (lf 5972893705)) (node (lf 46734412161093) (lf 109958276907060) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 8486484175180238897236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260743) (lf 1103512764146368586) (lf 3260743) (lf 3260743))) (node (node (lf 12013887651) (lf 954857684640038952) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 9150485880549023481910) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 1130488177992351752) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391869) (lf 666609717644263436) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000375941) (lf 112159514787904) (lf 855785095276511268) (lf 10000375941)) (node (lf 1433647) (lf 123153758814248) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 125352782102586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105595) (lf 137999044902938) (lf 2105595) (lf 2105595))) (node (node (lf 1187981) (lf 125351439925259) (lf 1187981) (lf 1187981)) (node (lf 136351858475160) (lf 1008900881645305900) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305045) (lf 8412697192288196706376) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 1130525564072607792) (lf 3227943) (lf 3227943))) (node (node (lf 981871590588432522) (lf 1116976278525132824) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907571875973) (lf 1117009263874179124) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 1117009263874359380) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539285) (lf 6124985639985762959368) (lf 3539285) (lf 3539285))) (node (node (lf 94569074278532) (lf 126450682724392) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124504285601153036) (lf 8265123229802647207990) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974899) (lf 134699301928968) (lf 974899) (lf 974899)) (node (lf 954846693215076376) (lf 828755799320117260) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 79791760605869320014209030) (lf 9329164352) (lf 1071947978162110502) (lf 79791760605869320014209030)) (node (lf 12819226795) (lf 954857684640104492) (lf 12819226795) (lf 12819226795)) (node (lf 135254830104774) (lf 954875276826345536) (lf 135254830104774) (lf 135254830104774)) (node (lf 69826975096895) (lf 134701180977188) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161240211) (lf 136348771008632) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 918834384642424884) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1117002666804592712) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 1130511271360757822) (lf 3260721) (lf 3260721))) (node (node (lf 6375596059) (lf 900803495471939608) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 1117019159478976564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738633) (lf 119855224012890) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 6494001586253917896712) (lf 3457381) (lf 3457381))) (node (node (lf 126456052433063) (lf 116553870164008) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449731143) (lf 100064014712886) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 1130500272888872972) (lf 2056419) (lf 2056419)) (node (lf 126450682626059) (lf 7231817312605183361044) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 548875) (lf 9329000500) (lf 891794095985967124) (lf 548875)) (node (lf 783720904639398026) (lf 1008916274136809512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843405) (lf 109959619084346) (lf 1843405) (lf 1843405)) (node (lf 8523800631) (lf 134702523645972) (lf 8523800631) (lf 8523800631))) (node (node (lf 918813498284261508) (lf 112159515197516) (lf 1071965575314260038) (lf 918813498284261508)) (node (lf 12282388643) (lf 981879282807078956) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 1035951066443415616) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 137999850078246) (lf 3211529) (lf 3211529))) (node (node (lf 12282224793) (lf 8264916047727113371672) (lf 12282224793) (lf 12282224793)) (node (lf 5570650179) (lf 119852807749684) (lf 5570650179) (lf 5570650179)) (node (lf 59930430971941) (lf 1008918475173527628) (lf 59930430971941) (lf 59930430971941)) (node (lf 3350935) (lf 1130514570432561222) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 9150593950447406153752) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098123517960) (lf 1026920777310011446) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315742797) (lf 136347898544234) (lf 7315742797) (lf 7315742797)) (node (lf 3424627) (lf 5682263784414951669772) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 123154631229498) (lf 8191264180520473935898) (lf 872488965)) (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1035947767908483130) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437688) (lf 1130494776270176282) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695903) (lf 119856096428122) (lf 1695903) (lf 1695903)) (node (lf 12819308727) (lf 8486421102795223040044) (lf 12819308727) (lf 12819308727)) (node (lf 6241869909) (lf 8412634141893413404744) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 134701583761450) (lf 3277083) (lf 3277083))) (node (node (lf 12416393353) (lf 8043600154838469885976) (lf 12416393353) (lf 12416393353)) (node (lf 97926090784102505085681668) (lf 981896874993221684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 8412724220483030745172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 138004682096728) (lf 3162443) (lf 3162443))) (node (node (lf 29139809902627) (lf 94565113888808) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291233317385788735498) (lf 8265060179407863906358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 1130494775062216712) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3506557) (lf 6272586616372495335436) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221666949) (lf 119852807749639) (lf 828759099599880230) (lf 13221666949)) (node (lf 7449485359) (lf 125352782102568) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 136347495776314) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105589) (lf 1103475378200330276) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 125352782102539) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 1026915280154820652) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 8412724213885960978504) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 138001461477438) (lf 3162411) (lf 3162411))) (node (node (lf 221197) (lf 954846689523925016) (lf 221197) (lf 221197)) (node (lf 125908377182341) (lf 1035947767908483124) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 8486511200076538052698) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 666607517547266056) (lf 3359067) (lf 3359067))) (node (node (lf 1026915284114751620) (lf 100059853537320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980237) (lf 981884782781349942) (lf 13758980237) (lf 13758980237)) (node (lf 811091) (lf 137997836943368) (lf 811091) (lf 811091)) (node (lf 1116976279800709144) (lf 792710507210866700) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 109961364447364) (lf 1008916277022687304) (lf 891813892698193962) (lf 109961364447364)) (node (lf 16040583343) (lf 94565113954348) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 112157300195392) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 1103512761596231716) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5704425491) (lf 83567179005976) (lf 5704425491) (lf 5704425491)) (node (lf 96114251527134608588390430) (lf 1026920777309929524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457348696) (lf 8265096220299510841420) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424565) (lf 138001460691006) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 8043699234030272217112) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 136347898544180) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 9150612004428334268512) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309929) (lf 8781397851398063046664) (lf 3309929) (lf 3309929))) (node (node (lf 57727112241189) (lf 126450682773544) (lf 57727112241189) (lf 57727112241189)) (node (lf 1827023) (lf 116553870213178) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 1103489670241091596) (lf 1859763) (lf 1859763)) (node (lf 9329164328) (lf 8781343814799604269076) (lf 9329164328) (lf 9329164328))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886734902) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1117002666804314152) (lf 1417261) (lf 1417261)) (node (lf 1646737) (lf 1026932871938015290) (lf 1646737) (lf 1646737)) (node (lf 16712130743) (lf 1103489670777962516) (lf 16712130743) (lf 16712130743))) (node (node (lf 253969) (lf 1035944469373550603) (lf 130854232637544) (lf 253969)) (node (lf 1387172460461703188) (lf 1116987273641459756) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357895706) (lf 1035953265466703936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 1103512761730449446) (lf 3326217) (lf 3326217))) (node (node (lf 1302675) (lf 900803493190074392) (lf 1302675) (lf 1302675)) (node (lf 14161584323) (lf 7114063924) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 1026932873683042380) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 134703462809670) (lf 3522881) (lf 3522881))) (node (node (lf 6644129827) (lf 9150620972045170425880) (lf 6644129827) (lf 6644129827)) (node (lf 13490495625) (lf 100064014368822) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 138000521404464) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 6493920523659648335884) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 126453166161978) (lf 747687705076613156) (lf 2483134469)) (node (lf 103915728511117) (lf 1035947767908483112) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 1026943867054456890) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 1130507970409906202) (lf 1007723) (lf 1007723))) (node (node (lf 1140957193) (lf 123152416636939) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 8265096202707324796972) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321741) (lf 918844283602698312) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 138001058758704) (lf 3178785) (lf 3178785))) (node (node (lf 3959676955) (lf 819738703521300504) (lf 3959676955) (lf 3959676955)) (node (lf 125907571876035) (lf 112157300195380) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365607) (lf 1008922873220038740) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440973) (lf 134706147213416) (lf 3440973) (lf 3440973))) (node (node (lf 29140078370853) (lf 3892740136) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982156300426) (lf 918834387998048310) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105583) (lf 134702523547656) (lf 2105583) (lf 2105583)) (node (lf 3408255) (lf 7453178237092054122508) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 125351036977163) (lf 882806693175001126) (lf 319495)) (node (lf 4228243495) (lf 136347495776296) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 954873077803057216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007261) (lf 134702523777060) (lf 2007261) (lf 2007261))) (node (node (lf 5570256915) (lf 1117019159478976523) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 9150620983040286703660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357932668928030) (lf 1008916276150272072) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309867) (lf 138002266783818) (lf 3309867) (lf 3309867))) (node (node (lf 172045) (lf 83569997774872) (lf 172045) (lf 172045)) (node (lf 8412670170696942895236) (lf 1026943867054456884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 8486529214475047567450) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 6125057697579801018376) (lf 3539291) (lf 3539291))) (node (node (lf 88859811084653856798556166) (lf 1008906378532012072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738445) (lf 9150593966940080570422) (lf 14832738445) (lf 14832738445)) (node (lf 2023669) (lf 1130488178260787212) (lf 2023669) (lf 2023669)) (node (lf 9328607272) (lf 101164465717260) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 221195) (lf 109960491778120) (lf 101166881767472) (lf 221195)) (node (lf 91880723694654925561987088) (lf 7379517379178834346028) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287234073) (lf 1008922871206674496) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105569) (lf 1103478676869480486) (lf 2105569) (lf 2105569))) (node (node (lf 3556941829) (lf 981868287690604568) (lf 3556941829) (lf 3556941829)) (node (lf 12819284126) (lf 4295442484) (lf 12819284126) (lf 12819284126)) (node (lf 1859683) (lf 9150539935839179931724) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 138001460822078) (lf 3359031) (lf 3359031))) (node (node (lf 253977) (lf 8043735262827291246616) (lf 253977) (lf 253977)) (node (lf 1035941177416278210) (lf 981884780365168694) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 59930565173291) (lf 1035951068054077536) (lf 59930565173291) (lf 59930565173291)) (node (lf 3441003) (lf 7010555456314998652936) (lf 3441003) (lf 3441003))) (node (node (lf 26940786647049) (lf 109955995140136) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 126450682822714) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 134699570364428) (lf 991349) (lf 991349)) (node (lf 1116987274916986924) (lf 828755799856988180) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1597573) (lf 100064887291958) (lf 855785094605422618) (lf 1597573)) (node (lf 24741897609229) (lf 1026932871938015272) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 112158642372666) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 134700107235348) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 1117009265149542484) (lf 1187979) (lf 1187979)) (node (lf 34638307680295) (lf 8412616112101741101100) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245001371) (lf 1117019159478976576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 134702523826218) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 1008889885857579032) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 954873077803057204) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 112158642618444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 138002265997386) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 94561490010152) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 8265042165009354391606) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 138004682154094) (lf 15906676941) (lf 15906676941)) (node (lf 3539321) (lf 7305577262904345001996) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9463472261) (lf 136347495383051) (lf 765702103586127908) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1026943867054456872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51133264076869) (lf 123153758814266) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007725) (lf 1130514567479771162) (lf 1007725) (lf 1007725))) (node (node (lf 3288473609) (lf 123153758814219) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 8486484153190006341676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761933) (lf 954873079279550536) (lf 761933) (lf 761933)) (node (lf 3195173) (lf 1130514568956166192) (lf 3195173) (lf 3195173))) (node (node (lf 6107389979) (lf 981868287690752024) (lf 6107389979) (lf 6107389979)) (node (lf 117111747322053) (lf 1008922871206674484) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 1026937271729553492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 828739306377019400) (lf 3375445) (lf 3375445))) (node (node (lf 55528894341157) (lf 116553870114856) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 8486457137089800208438) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753462198448) (lf 1130511267736879112) (lf 140753462198448) (lf 140753462198448)) (node (lf 3539327) (lf 7453223273088327909388) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79790579942186610048679940) (lf 136347495432203) (lf 999900283486847014) (lf 79790579942186610048679940)) (node (lf 11879702695) (lf 94561892728876) (lf 11879702695) (lf 11879702695)) (node (lf 1728711) (lf 1035937872303685696) (lf 1728711) (lf 1728711)) (node (lf 1810621) (lf 1103490771363348516) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 136347495776267) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1116987274044571692) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1026930674659786824) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 16443179112) (lf 3522861) (lf 3522861))) (node (node (lf 253979) (lf 7822320290746845429784) (lf 253979) (lf 253979)) (node (lf 12027628456416746422278) (lf 123153758814260) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273498665) (lf 1035947768177016922) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 7010501413119470108680) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 1116992771199516712) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 1026920779055136822) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1130494775330652172) (lf 2007219) (lf 2007219)) (node (lf 112159514787880) (lf 6272586620770541846548) (lf 112159514787880) (lf 112159514787880)))) (node (node (node (lf 1269899) (lf 954875280517398604) (lf 104465953390654) (lf 1269899)) (node (lf 11879702701) (lf 9150404810258172526636) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987481624) (lf 1117009263874179136) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3252619) (lf 1130507971215212582) (lf 3252619) (lf 3252619))) (node (node (lf 83572884127876) (lf 83569997578264) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362592305) (lf 123151745237044) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 8486484170782192386124) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 1130514570298343492) (lf 3359035) (lf 3359035))) (node (node (lf 794649) (lf 954846691000483864) (lf 794649) (lf 794649)) (node (lf 40136939708425) (lf 100062672142390) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 1035953265735155812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211631) (lf 891813890416492552) (lf 3211631) (lf 3211631))) (node (node (lf 1400875) (lf 125351036977192) (lf 1400875) (lf 1400875)) (node (lf 13893214409) (lf 918844280247222330) (lf 13893214409) (lf 13893214409)) (node (lf 2040053) (lf 1103512759985618956) (lf 2040053) (lf 2040053)) (node (lf 9328656436) (lf 792714904183635988) (lf 9328656436) (lf 9328656436)))))) (node (node (node (node (node (lf 286725) (lf 123154631229492) (lf 101165002719252) (lf 286725)) (node (lf 90068884532267570048622602) (lf 918844280247222312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101173961) (lf 1035937872303685690) (lf 15101173961) (lf 15101173961)) (node (lf 8121147495) (lf 1130494775867523092) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 1035940073810214988) (lf 107764488405060) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 94565114003500) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 1117012562409111616) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 1103492970520854566) (lf 3547567) (lf 3547567))) (node (node (lf 116558434312324) (lf 7379472332187444281368) (lf 116558434312324) (lf 116558434312324)) (node (lf 5570601027) (lf 109955995140148) (lf 5570601027) (lf 5570601027)) (node (lf 1035953273856082082) (lf 8486511192379956658252) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 138001863475268) (lf 3522875) (lf 3522875))) (node (node (lf 6510092313) (lf 8412724187497681911832) (lf 6510092313) (lf 6510092313)) (node (lf 48933166948361) (lf 954863182198341686) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176132714901618730) (lf 1117018060370149476) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3482023) (lf 909801898499457032) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 112159514787898) (lf 7453340374375221149722) (lf 1597603)) (node (lf 97318390292645) (lf 1026937269984591912) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 116556688949306) (lf 1745107) (lf 1745107)) (node (lf 1693419988130267224) (lf 1103512760522489876) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433739) (lf 1035947767908483083) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 7822338316140471222316) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 7822338331533634011208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 1130514568553513002) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853246472) (lf 7379517368183718068248) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 55530505183301) (lf 1117002666804314164) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820014244) (lf 981901274113589332) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293511) (lf 1130534361910591562) (lf 3293511) (lf 3293511))) (node (node (lf 15235113123) (lf 1008900880973791272) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 900819989488533558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 1103472077786349576) (lf 69826438324303) (lf 69826438324303)) (node (lf 3416479) (lf 8781316788803793485836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 116553870213127) (lf 101166076461092) (lf 11074117765)) (node (lf 3288719403) (lf 1035953265466703912) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 126450951569466) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056429) (lf 1130534358689366042) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 125353654567012) (lf 11879456905) (lf 11879456905)) (node (lf 136351858475160) (lf 9150593961442522431532) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305037) (lf 8486484168583169130568) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 138000521297968) (lf 3260711) (lf 3260711))) (node (node (lf 119857170497674) (lf 83571339903000) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377247941) (lf 116556688949300) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 116556689129556) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178841) (lf 828743704423596040) (lf 3178841) (lf 3178841))) (node (node (lf 125355869642914) (lf 136347495333928) (lf 125355869642914) (lf 125355869642914)) (node (lf 100344827939107644646129676) (lf 8412697182392592056374) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007715) (lf 137997836812296) (lf 1007715) (lf 1007715)) (node (lf 1008889888743620632) (lf 7453250294686092181516) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 83572548509828) (lf 918844280247222279) (lf 792726999885283370) (lf 83572548509828)) (node (lf 16040452267) (lf 981879282806980652) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 981896874993221696) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 1130525563267301412) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 774702701744554008) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 954863182198259764) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338141) (lf 109959619362888) (lf 6510338141) (lf 6510338141)) (node (lf 3309873) (lf 1130512370872401982) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 9150485864056349065240) (lf 6375858207) (lf 6375858207)) (node (lf 113812943986883) (lf 126452293746740) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500738601) (lf 1117012562812010586) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506533) (lf 828753600028393480) (lf 3506533) (lf 3506533))) (node (node (lf 1035927981531652258) (lf 119852807700520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449862223) (lf 1116992771602710582) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 134702523580428) (lf 2056403) (lf 2056403)) (node (lf 126453166161960) (lf 7305604288900155785236) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 286739) (lf 136347495333899) (lf 909808494495481876) (lf 286739)) (node (lf 95669055742090) (lf 1026930672914726952) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101173905) (lf 954875276826345530) (lf 15101173905) (lf 15101173905)) (node (lf 7986798647) (lf 101165002874900) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046280383705464964) (lf 981901276328181844) (lf 111063023288394) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1008900880973955116) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 123152416636992) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 1130525563401519142) (lf 3227913) (lf 3227913))) (node (node (lf 1302681) (lf 9150359763266782461976) (lf 1302681) (lf 1302681)) (node (lf 6644392003) (lf 123151745286196) (lf 6644392003) (lf 6644392003)) (node (lf 57731139018789) (lf 8486529206778466173004) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 134703462678598) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 1008889887871205400) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 1035927976698970166) (lf 13490512069) (lf 13490512069)) (node (lf 7315742765) (lf 137998105485324) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 6051198665889813790732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 125351036928011) (lf 84669375381530) (lf 1409359877)) (node (lf 103915460059277) (lf 116556688949288) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794259) (lf 119853881704506) (lf 1794259) (lf 1794259)) (node (lf 140754200461496) (lf 1130496975293464602) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 12416639143) (lf 918828889097732140) (lf 12416639143) (lf 12416639143)) (node (lf 6241869901) (lf 8486421118188385828936) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 138000118644778) (lf 3375389) (lf 3375389))) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681079912863791333380) (lf 1008918473160097844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 8486511196778003169364) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 134705073422430) (lf 3195211) (lf 3195211))) (node (node (lf 55528088969251) (lf 1116987273641295912) (lf 55528088969251) (lf 55528088969251)) (node (lf 120410282221763) (lf 8412634131997808754742) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 1130496974085505032) (lf 16040911055) (lf 16040911055)) (node (lf 3539325) (lf 828747003226963980) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221798021) (lf 123151745286151) (lf 7010555472807673069606) (lf 13221798021)) (node (lf 3154468903) (lf 126450951569448) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 8456585274) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105565) (lf 1130496975964553252) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 125353654730852) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 8486511190180933402696) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 134703329247300) (lf 3195179) (lf 3195179))) (node (node (lf 761883) (lf 981868287690801176) (lf 761883) (lf 761883)) (node (lf 8412670172896167502018) (lf 119853881704500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 1008926170412744794) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 6051225685288554807304) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642884) (lf 900819985864507432) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 8412724203990356328502) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 1130534357481406472) (lf 811059) (lf 811059)) (node (lf 83571339624459) (lf 855785093665898508) (lf 83571339624459) (lf 83571339624459)))) (node (node (node (lf 109961364504713) (lf 1026930675532202056) (lf 101166479114282) (lf 109961364504713)) (node (lf 8781505959783715651750) (lf 1116987273641361452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972287513) (lf 1117004865827602496) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544365527102) (lf 1130534359360454692) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3556974613) (lf 900803493189976088) (lf 3556974613) (lf 3556974613)) (node (lf 96114251522628260181950494) (lf 1035927976698888244) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321437) (lf 8412670172889455689804) (lf 15101321437) (lf 15101321437)) (node (lf 3473717) (lf 1103503967247908926) (lf 3473717) (lf 3473717))) (node (node (lf 1564831) (lf 8265060162915189489688) (lf 1564831) (lf 1564831)) (node (lf 15503794375) (lf 100059853570102) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757233557544) (lf 1026943868799320160) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3342697) (lf 828755799051681800) (lf 3342697) (lf 3342697))) (node (node (lf 26940786663433) (lf 7114014760) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958095) (lf 119852807749690) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 1130511268005314572) (lf 1728691) (lf 1728691)) (node (lf 94567328596012) (lf 828752501322055700) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1138821) (lf 100064886784054) (lf 765696604954247194) (lf 1138821)) (node (lf 26941055131685) (lf 109959619084328) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843345) (lf 1035940071326974010) (lf 1843345) (lf 1843345)) (node (lf 2023655) (lf 1103490770289606676) (lf 2023655) (lf 2023655))) (node (node (lf 647199) (lf 1035944471856726100) (lf 909835983359918150) (lf 647199)) (node (lf 11363716796102272647188) (lf 7527172396562072010796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584816600607743361050) (lf 125351439925312) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 1130534359494672422) (lf 3178765) (lf 3178765))) (node (node (lf 1499283) (lf 918817891967991832) (lf 1499283) (lf 1499283)) (node (lf 15235326147) (lf 136347495432244) (lf 15235326147) (lf 15235326147)) (node (lf 107598678058756990325784612) (lf 1035940071595622476) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3547567) (lf 138001997692998) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1035911485635477528) (lf 11208532131) (lf 11208532131)) (node (lf 110514207752328) (lf 7527172402059630149686) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941733) (lf 138001460928574) (lf 1941733) (lf 1941733)) (node (lf 3449251) (lf 828743704692031500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 7114014727) (lf 8781397866791225835556) (lf 4630618117)) (node (lf 103915460010125) (lf 119853881704488) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1035951066443415610) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 1103489671180615706) (lf 1007707) (lf 1007707))) (node (node (lf 139277) (lf 123154631311456) (lf 139277) (lf 139277)) (node (lf 12819292339) (lf 8412670155297269645356) (lf 12819292339) (lf 12819292339)) (node (lf 794717) (lf 8265096218100487585864) (lf 794717) (lf 794717)) (node (lf 3244321) (lf 1130507971886301232) (lf 3244321) (lf 3244321))) (node (node (lf 6107160603) (lf 83567179153432) (lf 6107160603) (lf 6107160603)) (node (lf 117111747289283) (lf 1117004865827602484) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780391) (lf 8486529211176512684116) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457357) (lf 138004682096744) (lf 3457357) (lf 3457357))) (node (node (lf 55528357437477) (lf 4295393320) (lf 55528357437477) (lf 55528357437477)) (node (lf 981896882577490058) (lf 8043735279319965663286) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958065) (lf 138001058430984) (lf 1958065) (lf 1958065)) (node (lf 3441023) (lf 693631314334793740) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 125353654517824) (lf 891813892429758502) (lf 581639)) (node (lf 7449468967) (lf 8456585256) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 981894675969933376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 101166076616740) (lf 2007229) (lf 2007229))) (node (node (lf 1220755) (lf 1117019160754192486) (lf 1220755) (lf 1220755)) (node (lf 11585104751532957843482) (lf 1035922480751755308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357382577569822) (lf 8486529204579442917448) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391789) (lf 16443179096) (lf 3391789) (lf 3391789))) (node (node (lf 761877) (lf 1116976278525181976) (lf 761877) (lf 761877)) (node (lf 8412670172895966150788) (lf 1035951066443415604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1026940568922259546) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 6272631650169745866760) (lf 3277151) (lf 3277151))) (node (node (lf 88859811120685952419553286) (lf 1026920777309929512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 1008906380545622070) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 1103472078054785036) (lf 2056437) (lf 2056437)) (node (lf 4295294987) (lf 101164465848332) (lf 4295294987) (lf 4295294987)))) (node (node (node (lf 352267) (lf 1117002668079775816) (lf 855780693203468336) (lf 352267)) (node (lf 11215841098488869093392) (lf 7527091331768779194412) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769369) (lf 1026937269984591936) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 1130500274633703462) (lf 3187075) (lf 3187075))) (node (node (lf 5704687637) (lf 1008889885857480728) (lf 5704687637) (lf 5704687637)) (node (lf 12819218590) (lf 109955995090996) (lf 12819218590) (lf 12819218590)) (node (lf 6913040483) (lf 954875279644983372) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 1130534361105285182) (lf 3408183) (lf 3408183))) (node (node (lf 532511) (lf 8265096191712208519192) (lf 532511) (lf 532511)) (node (lf 1646665) (lf 1008906378532044854) (lf 1646665) (lf 1646665)) (node (lf 59930564976683) (lf 1117015860944126048) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 7305703361494888349704) (lf 3457387) (lf 3457387))) (node (node (lf 57727649128485) (lf 116553870213160) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 7114063930) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 1130525561656688652) (lf 958565) (lf 958565)) (node (lf 3892740107) (lf 765693306419363860) (lf 3892740107) (lf 3892740107))))) (node (node (node (node (lf 1204363) (lf 4295442439) (lf 882806692369694746) (lf 1204363)) (node (lf 26941055082509) (lf 1035940071326973992) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 981901273039798330) (lf 5704933395) (lf 5704933395)) (node (lf 66528440295513) (lf 1103503964429336596) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302673) (lf 116556688949259) (lf 1302673) (lf 1302673)) (node (lf 65425170161703) (lf 8486403088396713525292) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029675210) (lf 126452293746752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 138001058709546) (lf 3211535) (lf 3211535))) (node (node (lf 1677893641) (lf 1026904284635496472) (lf 1677893641) (lf 1677893641)) (node (lf 15235375299) (lf 1008916274136809524) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 1117004866230616140) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162439) (lf 1130525565817438282) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 819749693805658152) (lf 11476983971) (lf 11476983971)) (node (lf 58829040083011) (lf 8412616117599299239990) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906676909) (lf 1103458883646619656) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 136348770959418) (lf 828759099465662500) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 1035951066443415592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51133264076821) (lf 1035953265466703930) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007709) (lf 137999044771866) (lf 1007709) (lf 1007709))) (node (node (lf 401425) (lf 123154631475296) (lf 401425) (lf 401425)) (node (lf 136901614297241) (lf 981879283881033772) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 9150539933640156676168) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 134701986283568) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 1008889885857628184) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 1026937269984591924) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 1035944469642133588) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 7010393326728413020168) (lf 3391829) (lf 3391829))) (node (node (lf 88255274378863047984037892) (lf 119852807651368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710733) (lf 954863183674900534) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007735) (lf 1103490769484300296) (lf 1007735) (lf 1007735)) (node (lf 83572212269080) (lf 738667310608580620) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 79791760533807327459983364) (lf 136348770959424) (lf 101166210678822) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 94562295382060) (lf 12819243183) (lf 12819243183)) (node (lf 1827015) (lf 109958276907072) (lf 1827015) (lf 1827015)) (node (lf 9445858999802391134396) (lf 1130512369127571492) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1269907) (lf 136348770959466) (lf 1269907) (lf 1269907)) (node (lf 35738356244535) (lf 100059450884148) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 1035937872572366920) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 16845832296) (lf 3178801) (lf 3178801))) (node (node (lf 516127) (lf 8265042148516679974936) (lf 516127) (lf 516127)) (node (lf 98531217785703672605851654) (lf 1035953265466703924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 9150621008329054142554) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375461) (lf 738665112659066888) (lf 3375461) (lf 3375461))) (node (node (lf 100067236438178) (lf 100064014286888) (lf 100067236438178) (lf 100067236438178)) (node (lf 6375989323) (lf 1035927976967716918) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1103475376589717516) (lf 2056439) (lf 2056439)) (node (lf 116557561364520) (lf 6493947549655459119124) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 1400971) (lf 981896878281670732) (lf 104465953521726) (lf 1400971)) (node (lf 11879686289) (lf 94562295431212) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987383320) (lf 116556688949312) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3318163) (lf 1103489671985922086) (lf 3318163) (lf 3318163))) (node (node (lf 954846693886673028) (lf 1116976278524985368) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 126450682773556) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 981896876067078220) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 134703328460868) (lf 3391803) (lf 3391803))) (node (node (lf 532497) (lf 9150539907251877609496) (lf 532497) (lf 532497)) (node (lf 57730333745223) (lf 1116992771199549494) (lf 57730333745223) (lf 57730333745223)) (node (lf 58830516477995) (lf 9150621013826612281444) (lf 58830516477995) (lf 58830516477995)) (node (lf 3244399) (lf 101164197281800) (lf 3244399) (lf 3244399))) (node (node (lf 58827831877675) (lf 126450682822696) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101190349) (lf 954873077803057210) (lf 15101190349) (lf 15101190349)) (node (lf 2007269) (lf 1130534357749841932) (lf 2007269) (lf 2007269)) (node (lf 109960491499572) (lf 855785094202769428) (lf 109960491499572) (lf 109960491499572)))))))
set_option maxRecDepth 524288 in
private def p35179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488612e912aa43f0bcc908521d8c0a188a3a7c7a70e9d486e3048623054207c417f521984e2168c2de47958f2e1e5290bc6a5013548564f78a57242a0b845005215a422485415689ef14ae18c44ed828b0c1a0a8c37b87a70dfe0b5290ad2011c651cfe3d3873ea42717ec1438294a423480471a520d84263a82651cca3241a313a907cbf71947483c16f82e91945483e5f282e1172148361718b7ca417082436886cf0f1e1e8436286e1241344fc171827aa40f0a1c14952059dd20f8477b5203871200cc030520182d245028ffc28b05d20b523d8c7b30f6244428fece2f0afa38f2863d0c71b49133e09f84cf1c8147ee1f780b0a3f30fec27151f7807e47628e5c3e307be472a8fac2ad05f547ce0cb81c4a3e307ec7225133813e029489951efa3de374c0a58dd4a3df05540a68e02a39317ec8e451d98192019a8bad1d904da45d28f6c16f055a046a8e4c287239146b62ab90eb235947ae102809b22aa1b3a8ecc271237d46f68ec91bd1bc147a60608066a3cf03241c9806ea3cb0f941f083db238a19fc6f98393223700f488d51e38c763a9c8758ea4a2cb01541269164a3c3064429c81d8a3bf015489f81d70a723a928eec78f0d89476e0f481ef1b51476610f82191c9d475e0968066a3ab1adc8e9c78f0d1d474631d8dc321d637028e7c57d1d11473631d83e107ca472e74490eb1d09472614990ff05a91bf63d986fca38f14bc29c8f16a38b18ec04090eb076a0f346f851c38bf60a4c8878622a3831b3c8c48276a37f191c32285bca37b085c6ec51bb9d1214e4786518ba316021a34cc7a10d3144e689c8276a37318ec7168e3d0a7243ac71d50b18ba6190c85887888cdb1a2433651b78bea1a24888514b9be2117c6fb475f8a2a174c8a5875ea36b03148a7467d80f202fc02a845f1d56059404d86a10cfa0bcc362829b03ad46ce03b80550322467410286c323631e843675181a3021b128d7c055233946b67448dc3233a02f4872517b8d3a1e7c34b517380f645ca8a4c3e9229119fe1f083e51e1919de36086c90cee19fc345872722f546ae350809aa353026c34e86a10cee19f4345872322f745ec03051a78f1e1c8a8d2c6c90eb21c9a8d1c05500ae3a128d0c18b0425467e8a18edaa33b06440ea519b9d76466629c9198a29301ec31d9148a3330c241b251978046084a8cac63b07c20f948c9cebd21d63aea8c8c57d061212341d6518fa1d63c4a8c6ce3b21d638f28c5c69923131e843705187810246161f480b0a30705346f251818f1e1a828bfcdb703f63b7a8bec09b0d4a09e4373c67f0dcd45ee004835ea2f301d403b8e2ea2ef09a48bac16f05ed45ce01e808aa26f017404d91370d1545c613482ab03bd1ab63c086aca2df07fc4f985a513d945b61c78352a2d714a41b2516985560bca8b3c26505ed459604d86a10cfa1b1489f829b05e545368a686c0a2c71e7c36051618f421aaa8afc64b0c8e08fc121807f04ca456a8aec24322b7066410951598f3e1c7a8abc09b0d5645563d0869ea2a7097c17b5135a26a053403d8dfea2a30ab4896514f808e022a8a6c79f0d15452e3d98788a2930f341da50d5810243528a3c67f0d9145163d38772839f1b2404d867f0d49071e0e3801b039d450e15682f2a28318ec89ec07d227944fe0c881d2a27b037c0a4513b84ea44e604d86df226f1e7c34e5135829605347148dff2267011404551318c760f8c1ef912f9e3643ac79342f585ea0bca896c09f01420bea895c19703bd44a60cb81e0a24f01ac892c09f01420bda891c6050cd6428c3105121803a447e01381c4a23b010c861511b818201aa88cc66b0d131ec434487a38f46190a88bc63b222b01f40a450a58c0a429217ac2ad1dc10bce17a80ab05e51bee300833d09921142343c6870df543fe87f86fca227180431541a18342068c2f846858d0a1e6a888c605220543e687c86fca21f1e4c375c7a70dd51a0e3ca86830e260bfa886c61b221717f43388628a213067401451079586060c54851058c1a19b2387c70f0deb1ecc37a51038c6619b2880c7b121ff1ecc37450d7852a1bb632190d70dd918962fa86248f1b1e342e947418f2e1d02354c6850d5143f602581c8a1f71d4c3ae87048e9b1ecc3a650f98f661e4287bc5fd0c5143d63cb86ec8417099410550f38c1a0b8c15050f1803200941a850ef818e019a876c0db01f9432618c90c8a1d702041f88319077143a606b80fc8c5f19cc31750e781fa008c0e54001800e000412481d521cb09dc871c6c10f3e1b7a870c09f0146138a86fc6130c59437630b8374a1b702a401450d98c861d8c86bc7970f5106760cd819d0be143561f983b8a1a7184c31450d187f602c2867c6110c5943362fe862ea197031c03550c981020fc41d844f189e213bc32f50c79b8612346e450bb81020c4c85d50c587d60e3c1888374a18703241ca806aa1830fb427150bf87d60e4c1ba50bd81920e5403450bb87960fa41d850b98c860bfc3d287a70e2142de30484770c4942d624890b38c861d34858c7b30f4542be2fa86230a2a42b63c987618f4e1d8236dc6430db61e1c3d550ab898e197a854c637095e0e8424b50a78956124a852c6230cd6428e3c881458f661ec2072c0e5028942862fa86090c49427e215842d0051427631c828b05be0b4a0f3c19f04c6079a310c5f50c41) (ReplayFast.packedGroup 6 0x16cc294920102b60294029863b24ba075c05d918d2532084c013818b0772073c03c8e3ca53345e47178191039d463631d83df07c646320ebc07524ba484443180ad015619842d9852902b60294029863b0bca177c05d855306b643ac94c818b001e001c0c8821323c60f7c246809b0d3a1a7c35086a30f3e1e843c787810d161aac362875700ba05040eb82e902fa134a94cc1cf03aa0f7c360879f0b6e1b7c9348ebca4bb19840f781f30b6e3b1a908c863015a02ac33085b30a5205bc0b8815b00a648449068ef100ea02ec932925d039d499631d83df07c63ba492dd0eb1dcd218e055816f10c60954124824f24223a849508eb690c702ac0b792011c5a39f4128824b1ce639dc92792428cc305bc33086bb8d76095c12c8e7c8d773a5c12a8ef68cc302ec0b781712402056c05580a500a6198474b8e471dee3ccc898807501361a743cf868b0d76218c7588213041e062c0cc82151cde07ac01881cf00c206fc2ad8f3690c74804723807502b6014c898809b0d3e1e84367809f059e064410182152269198605d816f02e2480431d86611d1e3bc472088631d560b3c92d83e107ca463e8c78f1ea4b7218c75581912402390403a815b015a0294029863b01361a7c35087a10f1e1b3c39182090afa3c7c87583b91e260c04189853924ca3c0a431d2011c8201d40ad80ad01560294029863b0426009c0c581990772399c78f81eb00620f840e7809b0a5214e434e8f130f3e4a4a330c0bb02de056c029863b07ce4a74330886300ea026c350878f0e464a6492d8e7d1d1239dc33392a6a5530bf4644525b81564aa492d81ef03d6394a954c16f0156029431d818b031a48341098e530cce3a9c953c2fd091a322292dc3e702b6014c03a809b0d421e3c362869d0f3e1b7c0b781d30536496c05580a51d423adc10792a3842a09da92dc66724b60bf4951925ea4b701d41f3863b1912496c951c48d1d79218e0b783e72402056c7168e351c62199c0f782fd10c6496a330c16f253a0f9c900815b00ee19847168e351c6207bc17e925aa53b0f9c05d920102b602b405280530c764a747018e2d254645e471791fd013615f487583b90d4246e471d830106261e3c71c872324c94a8e900815b015a02ac05280530426493c9228027031637547158073005a07ac04d81cf0d3a14a429c879f1c764a4e3459292a53b0f9c05d815b00a601d404d86a10f1e1c8c33092990d461e043ab816f01564a8c333929d091a3a9c92792a5829a37ca951c0ab1d424a86927929f829a37aa94ec15b09ad4a6e31d8ea11d4e199c2468d60a53302b405580a500a618ec1cc83b9004e0c0418982131d4639cc94c91e28cc30f9c05d815b00a601d404d86a30f021c2c350878f0e461a7c3d0872f0d9e05bc05680a50c76198487583b906020c4c8a49243253605346f8529b80a614e41af837d1bdf05346f752998a724992330c07507ce056c31d8631253239f49068d971dd21234186c57d185e08146b283ab075a0b44330830ca53318ec3188667059e30cc1778c4f091a122c242857b0ae63a246cc9297853e0a74858430f8afa30ba0e7c1cf03a90c362ca830d061e053c85852958afa3a8292dc25700a602f492d50e3849202b405585b30a520754871827aa5270dd41bb80608f171e9c3c585d2a5230b844e5528f842a080a92fc63b24be0b7c1718c32a51b18ec5c48c8905d22fba945c1ef251307cc763528780a607ac018805ca50b07ec7495283a3a61b8a906c0ab014a062c0c8920ca5030f4c046527f8a5216ca93ec14d1bc149ee75892451cdd49e62d98ec8a4ef09441238eb6a4eb02b405583dd07c23c4c79992738a9216ca938c57d1e3d472e31d91caa4df0964758526d8176026a935d2470c8a191c2de85491d4a3aec7738251017a49a617e827aa4cf02ac8954e6b83ea07ec735526586fa0d7a931c52903c149861f39130a30346040eb525f8c762f341708b74a4bb07cc77a525b81361a743cf86df04f5496610a82809947328c5fb5155802a026c8aa86788dab1d6436a4e539ca63a6c8adc07f22b5495e92b8e46a48b06649225257859e3ac292ac3b91d79494e0cc823ea4a3096c73947298e1a1ca2927c07b0452083a926c3bb011945ee8bd809a845b011c11681990389492e34f809aa4933a6c1678eb6a48f01fc918524580fe089c1085171832e45c2921c14d1bb949068e9869aa47f0b3c101523782d6454a6aacd550742343a919c077040548762fa921ca45f0fac2a6521585c20bfa907c25b042547c63da86ff8f4e1bfa701d201241e485491b8e311c0636940f792329c0747c491791f71c0547c690a922f1c0648dc718923f23e2369291fc12f1c6548de9178e03246e00fc063923d8252019a91bcda5246e391291dc04b01f948e60618233050148de907921503e648ce71982af1c5948be9198e3101ce38cc90791ef229e38ac157922f1c66485471681eb025a3692919c64901ce483c71992150bae179c229923305fa38d41558e2d246b07c47225233962a03dc63d514f80f6030c119914ea45f38cc917920f16022dac58a82e1055a38d2917c0e70c92175c2f38453245d48c60cf8263042548be07780f712f948b61be8e38a45709740ef52298c46489e32187930f4e1e92912c5df2447179c232521f8f021a8a907d21f1946483a342c6850e85)) (q (ReplayFast.packedGroup 6 0x6bc1f785b30b6e14a494281d7082209e60d783ef0b6e4a1495680b11d7a192c32392ae83af12340b2807523c609e40eb8eaf07c602d41259130a55f01ec6f9823f04321fba956cebd1d4e192c32380c5255737cc11f92a78432472a208c63b010210441da52858c96191c03f820f042602c40cc9284a53b00441ae528f87de17942ef826d05f616cc15d8552882310440585285818a090a931c07f04ce084c013863b07ea0ee2926c24b03ad48b61f785e50bbe01fc91882672423154c2d95191a4e616dc75d5169a29237da710d1491bfd09e67558de1091a452475341d78b6e3a6a0d7c0bb03ae480405680ab0c7606bc13c8e3b21d649cc94e4e13859e050213cc17104f13826908866084f3075c9238279245a02ac05681af23220bd412991691d3d09e691681d704f206bc9318e212402491c8bc815b00a6026c0b786a30f021d5c34f87a10e5e1b3c355917902b6027c052863b250244d47048ee721d6052c0a68ee91c2637ac2be8045249a0eaa704c63b059e38246198c2f21d649c63339270a26b3bdc89a82cf042a05040078202a50318ec7508eab1d62199c269818319111a9e353809aa35312c416786310afa123424783a5189e081c10483a91b36198c8d45275a48e3a949399132a323464412882531dce49cc77b5191a48e3a84752927324dd38860b88e20a267478c1f08eb09c3349bc8c84e098296053470c8df1229e44cc7048e5e9c43075c13c81af1c42498e31d85b724c23c4c93a867e9c43075c92381af24c605bc9338251059e48048bc815b00a618ec04d869f0d461e843c086cf0e1648b49408f131e6643ac0a5814d1e3e38846fb857d226608541035281a4ce0944167848d225e199c17586490c8a060c2798c3ca25f18ec89752678c763b9c77890eb091a3ba2931d1e3091a3aaa0d7d20103ae491c8bc815b00a648b493381af1c8e38bc94082530135464675082531ded06be0d79267245a48040eb924722f2056c029816f24ba3a8477b825301361a7c3d0872f24c646447745263a402075c923917924ce056c02981af245a3bdc7508253013602b405580a50c760ee493183131dc9135e33384d6a503499c91681d7240202b405580a50c764a741dc9263062638e2727c3bb076938260c7928e9bdf035c08241afa402075c923917924ce056c029922d24de026c6f7929d254e3a9c94283090d3e1e8439786790d3a1e7c38c868b24ce09e490081d7248e45e404f80a500a6052c8a78e091c9e01140189281011a3a8c1dd837d074e0cbc030813b035e0052953d22d1bde4a7490081d7248e45e4933815b00a649bc04d869f0f421b3c16792ab0406085495352aba45a075c1ad80ab031617942ef854d03c14a9e13c92a1813e02ac140525980a6026c350878f0e461a7c3d086cf06fa0c0c1af852903c2062c92c8202a53b075c92392012533380c8fe8e46875b15f41d65281813e0294940528583ae491c900927d1c5d49be128926e9bdf499c916920103ae491c8bc815b015a02ac05280530c760ed41dc83cb229237bc7588ea304b2498c04d4defa4ce48040eb924722f2056c055805304a2026c9318def1c71498e350878f0e460c04013805306fa498c1af5279829a37da933d22d06b648041f286611c8e452492ac14d1bfd48b62db8278a2fb45a476d427984f245f40b78eb6a2fb075c13c92011c6202b4055917d232a3b249398ebb07ba3af48a49182a2fb075c92382791d3609449008e31059e36548bc815b015a02ac029863b0c62026c34f87a10d561b3c397917d1d7643ac75e83a524e63b242be8c4f185e082410383a90cc6121c24791a9832a064c2ca90b0874b09441678011002605041d28208a2fb48040eb924722f209e474d825102b6014c04d86a10f1e1c8c05680a50c763b1c1c1917d06be0c041849254a2fb02b405585290a5a49e2898c1fb0706218e02991a88d1f0c04189922d06b919fe8758f1e8437086c85842798c8a191c13c85bc8cc319fc78d83dd1e4d09e689882790d1e085c33046e18d3a026a330c1d702e2399c3308eda8d1f075c898924702e23aaa13cc64703ae02b405585b30a9244c4900924722f2056c029864b24ce08fc8a482791d563abc7528ea702e607ec1ee917f227109e632381d70c96491c933823f229202b405585b30a9244c4900917902b6014c123868f02e6497413c82fd1c7638f41ee917c8d1f075c05680ab0b661524900924722f2056c02988631e263c7c1ee913884f3091c32381d70c96491c933823f229202b405585b30a9244c4900917902b6014c31d925d05fa0b3c8be827917de2fdc37186e107461e3c3d08f231e1a1a3c36781fb0706080c0038060a4cf075c8989247240245d492e82fd134207ec72291cb1d5d49760b88ef0a3970bf41678a7ea263075c90080ad0156472c1f383df07c6463489885b30a923c34908c14d2389472e90081d7248e45e40ad805310c605bc8bf809b1cd61a743cf86df24d21984766517fa4ee092c7504e6b813644e434e879f0dbe49a475082171cb1218e0eb80591cd645fc330c2af24cd075e900815b00a605c40b7886303ae38b473e8e8f239601d405d809b0d3a1e7c36f86611cee4a1493446618b6e19820ebc0ab0cc205c405280532422075c05d925d0b6e3b1417e90e3031606441098eaa83af218c05680ab0cc2) (q (ReplayFast.packedGroup 6 0x75c0d7825b248a133c1078213042a062c10d8dd9073a3c326ecc3f723090e7634f87a10cf21a743cf869700ea014c72f8df100620e7210dc07500a6026c34f87a10cf23764018927f1d120c2410d527f80a614e40f581ce9bb31a7c3d0867900ea014c7318dd9061200b410d526d84b201d40b1805301361a843c787231d4e39cc936927b88be3a92936c05323313c1e0eb82eb1e4e3c1c927c45f0cc13c1e758807f24620b7435d816300ea014c04d86a10f1e1c8c783924d88be3c6a783c3091e0e46a61c08f2c9e0f014c1ae457b8d421e3c362869d0f3e1a2c758807f24623a5c16e86bb035e014c93d825b03d60634943821303a604740118f0685d7058c03a805307f615ec923826b24e63a948d482eb0e461e3c350924d013515ee2db919f0af6117c8d4c221245a3a92110c35b07ba08828cfc24b04aa39da2bdc5b707f6058c03a805301361a843c787230d8a0bac22f8ea50af645a6133927e9e07099c942457b80a63a147528ebb00fe099c10981ef03160752175c3fb00a60bac184836506ba14a41c085b304ce3aa2175c35b044348b475341d783ae0bac110857b1b36467c7784d9b9e0601d40b18d9a9e0702d48b44d9b9e66094c31d90eb1e260f94040805301361a743cf86971b363b148a483e91c9e37da6cdc63b21d63c0c7998f1307ca094c029809b0d421e3c3918d9b035e45f612e920a9b373ccc78983e500a63a3c29c83628af7075c1758f330c7608848758f1307ca020403a8eab24623a3c12b85390af6366c778816322f915ee1758eab044202f42bd825b1d8945f604092311d1e3c0c31d90eb1e2645f443181ef1d893c0e31d90eb1e260df485d8f02a2fb06bc12d920a844302ec11051659d1e3ccc2f285df1e26155c4f7c539188d133e12d924e8443075c1758f331e3e0f841108ef11b363aac2be84cf22fa3a3a267c1d705d63ccc6cd8eab00ea04cc7338ec503de295c8b284cf13dd399e0d791529b3706bc8b3422183ae0bac79983e100ea014c0b1825901361a7c3d086ab0d9e1cbc110924723523aaa110c1d705d63ccc1f0807502c6014c12c809b0d3e1e843678e8f04423aac2be82cf03220822110c2eb1d1e075c79983e100ea058c02982590136121c247926d1d8a07bc11045378f1e1c8c8cc45358a720d92110c07f04b2026c350878f0d8a366c3189139042a08440c58199039e074c73385370a6a0a7411090b0a4db01fc34f87a10cf21a743cf869705d601d4029825b249e083c1098df7042a062c016839d89160e7410d4e4f8432393c2454e939d0a14b47495223a28639ea905c08107d2461606580b09def0bdc35d470b85ea3bda175c5df0c760bac87592228d4b014c74b8f1b1d923c2c0f7803306fa01822bdc081035e02cc8c2448b805a021a175c48d03ae49840b280751e4e482c3528ea705d63ba4134825f01764aca175c48d0d4a3a9c905824503ae3c9c930816500ea014c16786670916097475e80bd01361a8c3c0870b05fa0baa245c1d7091a3c9c3528ea724160914930816500ea014c9368485891a3a2433382cf189e15ec2b98d99090a122c0b286310d461e04385929705dd1a960eb926100ea0594905824500a6123412d8ebd017a029c9188e891e4e099477486670d4a14bc79146a581361a943ac87830b59482e0eb848d1e4e1214245926102ca01d40d7805324163a9c12992af255a3ba417d80bb01361a7c35187a10f021b3c38582bb25254ab675382cf0cce210405880cb25594abe0eb848d1e4e482c753825324c2059403a805324da075c246920b1d4e06bc95792b18d4a1d643c18f2704a6498433383eb1e1a3c9c2d6852d1e45499e79385e50bbe4ac2905c1d7091a3c9c930816500ea4ad49059266a56b02f405a8ebd249e37ca959ce891d7a07bc8b252b18aae46ec6255293835e4abc744819104a636640b280750c620b3c333820304120bbc2c7857b252d499e029807f2462084c74480270316066412b8e63013607ac018869d039e1e7c29492932375482e05481d7091a3c9c930816500ea06bc029923104263a24011818b0332095c731809b03d600c434e86a10f3e1e3c34586c500ba074c798c11d1e0f0a6c08d41d780ea06bc029863b027a075c783808121d60fd493183b91e263aac1898f0300660df48a48df7016a1044122826104d63b147478219032207bc101806123a61b42208c3f508213c1e0eb813d00ea014c78f8f07048a0984135826d04ce3b147478ef11d5602f40c881ef02c6499c7898f310746482c6274f3180a6026c0e7869d0a521e7c862868b1e06480c798526787ba073c2998f309e0f0fbc0eb8f1f027a01d40d785b71d8a4a147988eab02ba091c0fd80bd0b6614a402986cd1e2649cc7478191233a073c36283a30f1e1b4410446cd817a0f748984531835e0bda10dc13b0029075e03a816503ae0914130826b04da086c9338eb71cfa4acc77a421b83ae02bc0538485091612340b2813d00ea18ec10d90eb076a0f2c2068409256214ac77d83891e2d14ae1c1837d1e0d086e133826b04c2091402986311b323a9c75e8e89017a06440f785b11e464acc78690c51dfa00cc1c480610d161e7c36086cd233a074c10185310a560a7410d52b3817a0f8c299913083af12340d781d707de104495752b1981a133460152af85ee3ba20ebc48d027a) (ReplayFast.packedGroup 6 0x17942ef85571e2e3a1429c8c2d1ac20b3c3338ec79dda3aaa742c69f0f421b3c3558163026e01d42bd80cb226907661f786bb03b20fac74241d982c601d4029809b0d461e043ab81370bca177c1ad85571d8e058c03a805301361a843c786c5015e02a409b863b24d614e46168d61059e0ba43338eab23420762935c16300ea014c04d869f0f421cbc36786ab026e18ec3188f331b3a15ec1f492b1059e493e1d28c2f186605041d385770afe199425e80d501a642c2908c07f04b602c28eac0810769462e94e81409e2f18ec7898f1b0cce30cc1678ea51ddb096c7764efb80a6026c34e879f0d16018400381ce9ddb01fc1078ed384fe02c2763ce8f09ae3a5a742c1370c763c4c7428f1b0cce30cc1678ea5248a397c0f58a3a83af0d6c1ae836306020c2474691bb1e4d06566f584cf1d4104de05d813703ae065422f91431da514c61368530832b04dc0eb81951b1f117c77341379b1e065403a8053026e3bec763870b22ee0f9475b8eed049a0e040ae812501361a74350879f0f1e1a2c391805f00120d72763c35b035e065403a826b0b663b1c294841102ba4a3c75b92771dea1b347744efb826e363c0ca807500a63bec38583e51b261dcc391878f0d42057404d4efb9b1e0d6c78e8f1707ba065477d826d1e573ba48a4929e9df70d6c77d4f1d8bca177c12292109e2f0d6c6c781950bca177c78b83811dda09b49084f17826e363c03a805302ba026c34e86a10f3e1e3c345872306ba0c0400483091d1a018475e81ef1d113bee2f285df242104de1ad81af1b1e065403a8053026e45f412e85b70e161984763825302ba026c77d8d991dd13bee184825d035e014c350878f0e460d9429481e100423bde06586629d8f491c7508d9985760bea09bc19506b6363c314870b07ca01d40d78d9900a6364c391878f0d4204dc04d4d9387ca0d6c0298d9306020c2474691bb040e0d8a746c63b1d0302041dc4d99848a3bda6c9c3e500a60d741b283810a723a326c7c3ed03ad1dce12682571ced065605d81948cc7097405846298bca177c8c541938d561b3c3978192832b075c10d8194873709ac208421b810218ec1f981af09c610341da41958436075c0ca830b073614ea247c26b24e50e6e0eb821b032a18ec0d783db09c60b3c1cd83a3081a30621fbc2fd17ed0c2e31d81af07b6138c27282cf02c6014c1ad83dd0cc2081c13c8f1d04c209ac0928ebd1d1207bc17e806523aa06220cac21b04a2058c0eb807500a6026c34f87a10d561b3c39781950616064c29d430b832a086c128807502c6014c04d869d0f3e1b7c16e81d70616493424783f70a77117c786448f84d649cc2d9848f1d763c5c0fd926a891f0974138919087ef18ec0eb81af0616138c10d825100ea058c029809b0d421e3c362869f0f421b3c16785d70bbe1914959819104120e841fb8487081a104c3148c1d182e2ff45f58c1b05c6157c89f81ef1d8d121e02985292516073a1fbc5b724990c2e1fb83fb1e35065610d825100ea058c029809b0d421e3c391869f0f421cbc36786ab059e075c26586310a76064c6cc8207032a0d72103c3811e390656367807500260c2c10484b10ae642d20c9c2cf04a2058c03a8631091e121c1d2857d0752082441d8207189e0eec2ca818f032a064c10a8663010a42c46c78d93008e024a29dc21b059e14ec3b98f2704d609e23b9c21b04a201d40b1805301361a843c787230d3e1e8436786ab074a493c1358e808a773bec10d825100ea058c029809b0d421e3c362869f0f421b3c16781d7099618c47958e891d7a06440f78209040646742c784fb0b0214ec3b987a70f6a19a44f94f2b8436094403a816300a6026c350878f0e461a7c3d086cf0d560e941ae838307023caa77dc21b059e3bec12e924f04f23c9a927c21b04a201d40b1805301361a843c787230d3e1e8436786ab03ae0e947104efb86b6075c2f285df1df63c9c1fd918b84c2484277dc21b04a201d40b1805301361a843c787230d3e1e8436786ab03ae0e9471082611d0346a41ae4e2180a60fb41ae8365070214a42d98f2c8437058c0eb80750c76086c1cc808121d60fcc1da83b90776009c1898e811e0e48c493182130422096c10a8e21225e3a1475d8efb03de00cc8e2918b252d388631d90eb07ca3c2c71086a5006649040434f07a29249f2740c63b07e602041dc83130602009c87582dd00a63c1c918926304261aec12d809b0d3a1a843cf878f0d161c8c3528e81255a3a12740c05306ba0d941be85391d013c1e31d81af07e602041dc83010732014c8f192af0e461e3c350809b048a1044937421b83ae0bac9278f0704b2058c0eb807500a6026c350878f0e46086c9238ea724f64ad69238309255f014c1ae853587023aa210dcf0704b2058c0eb926d043614d40eb816300ea4abc959c45f1d094abe12c80530136117c95652a3a5460842956c07f0d421e3c362869d0f3e1b7c3458259035e014c75d81ef252e08541088023031606640e98e5f05364a1c08e811aa52f096413b453584b201d40b1805301361a843c786c50e460d6c29a8e8923763af40f781d500260d9229ac07500a6026c350878f0e460c241ce853506b94a4e03f869d0f3e1a2c02982130332392c01881f500c214d61c08e8c873b0c24029809b0d421e3c3918534843701fc03a80530136)))) (q (q (ReplayFast.packedGroup 6 0x57433f807500a614d473e8ea10e1607bc03f85390ccb073c0c58211042a44e229ac48702ba01d402986bb01361a843c787230cfe14d474b8e730cca364a6cac4d71d1d199605792928a6b04dc24385df0bca0d6c2ab815d00ea014c35d809b0d421e3c362869d0f3e1b7c33f81ef0a6a01fc89c827b042a497c108829b0316074a29ac35b0c763ac48ef8539185a0ba46b0448782ba19fc069807500a614d4332927701361a743cf868b1b2a3b9c73e81ef0322121c6ced0c51dca480c77a4d9580ea014c04d869f0f421b3c355867f026e18ec1678c33105605040078203042a086410b8d95157b014c04d86a10f1e1b1434e879f0dbe07bc904466587de034c0d786651e063a82332c15d07de19fc069824b1b3a1994757838b1d5114d629a80d324ee19fc09b807500a618ec04d869f0f421aac3678abd1cfa0b3c4158141001e080c10a8219042e36566ee91b51c952af6350878f0d8a1a743cf86df00a607bc89f919d053614cc13d925f1de914d61ad867f07de48b478e8ea102c614d4332467f81a604dc0d7863b0cfe365476491771cee2af475d8e2107d6366474d857d251228da6ccc26525092af68bb8e771d92192c31d85e50bbe191c1ad85390aae35746168a3503d636640fe857d03fe3af455e9149047d366674d82651ca53656298867f81a601d40298eb702c63654764825901361a8c3c087570cfe3aec75b8ec902c604dc22f84d71d8919fe0698eb702c601d40298d951d92096404d86a10f1e1c8c09b8d99248e19fa6cccec91b320fb46c94d9581a63adc0b183ef1b2a491c135867f2321365606983ef1d6e058c6ca813700ea06bc029863b0c62467c04d869f0f421aac367872f1cbe3aec7108f0308be3a6c924924f1d89397e0698eb702c60d6c916867f9d3619fc1c08ec09c4318ec8c94e1383de488a1d3c07500a6026c34f87a10e5e04dc0158009000e00b41d38e131bfe0eec10a80929c2701d4029809b0d421e3c362813703de44ec0e9829b24bd36760d78f029b330d6c2ef85e50aae18ec75b8e771d923b143b9c6670a72358233fc07500a6034c93b809b0d421e3c391869f0f421aac0fe81372492462a332c07500a6026c350878f0d8a1a7c3d086ab0d3a1e7c36f868b026e39cc75081ef00c20014003814103a60b7c13d45a78d761dcc17a41d780c21a2c3cf871f06b9034e09b81af0c7609c40eb924704ba034c1ed866524ea464433f870b019602c445885a7115919fe9308137035e18ec18782cf0cfe20ac6ec466584ba0d6c90585b70cc1034e0ae81d704ba06bc6cc80d303ae09749238271026e06bc6cd91911c263c443328d9c9c271c2c065920b1e2e02c2332c63b0cc9367631d8eb11d42199c06588b10161366e1f683ef01aa081c6cd857b061d366e1f58ee68af718ec16786671865081e1f783eb1e3503561f58ea481a7034c0eb81af04ba3662069c1d704ba491c09b8075035e014c2db8e1901361a7c35087a10f1e1cbc39180d501a6384c6cd917d1d0a081c1848ec71c41034e03a805303ae491c12e80d30b6e386404d8137035e18ec2bd8665859e20ac8c240d383ae491c03a805301a60fbc70c809b0cca0fb477846658d3e1e8439783ef03ae491c1f68d9a81a7075c12e9247026e01d40d7805307de386404d869f0f421cbc06980d59d421c2c9058ec71dd1034e03a805301361a7c3d0872f0d9e1aac05181d704ba04dc31d86310af60b3c6178c3324b2050433386651e16004400780d501a6367485d82032562163c2bf8e5f074d3c5e7048ee89e2309749238137035e18ec187924d22fa49ec1678c2f105615f46ec8f0c861f18ec7898eab1e6643ac167830f1e3d384e350878f0e461a7c3d086ab03ae04dc03a81af00a645f41ae8e850022384a6cdc13700ea3ccc7558d9b1e3e3b1e18483ac9d0b1a843c78723248e4ad4753457b8d461e043ab813709ae15ea6cbc16302ca3bc20ebc1af22a6075a186d18101350766127913e83af04dc0d7863b03ae032c0ec83db0b6e48141d2925a83b3075c0658137035e076477883ed0b6e0e946c741d983ae032c6cb8e7d026e01d40d780530c7618c40b281d90b6e1aec385809b0d3e1e84367872f074a3b9c8758ee91c1202c412d8ea103220c3272fc4bd2161382631d807f252a22b21d2c70b1cfa18ec2f285df06b614e42ab88a91aba30b4058825b1d4209f40ff8abc83b3075c73e807500a60fa41f583ef1dd23b9c35d870b061214e404d86a10f1e1c8c1af83831de9075e09b81af03ae07642db83a51803117c33fc3db1c110e9631d83db035e138c09b813306b60f943308081076a482c85d840704b614ac92b8c0083b30f6c31d85b724c23ccc1f283e10cfe3c5a0ebc16300ea014c0ec83ed0b6e1aec04d86a10f1e1c8c0eb8d93256607641f6816300ea014c2db86bb01361a843c7872303ae364c34e879f0d16117c7888125250e053472f914f1be1075e029924d2352075a0ecc137035e18ec0ec85b7074a3a3c74b8667019630cc45880b1059e49421d2c16300ea014c0ec85b70d76026c35187810eae04dc31d8e8506b643ac1d28ec7059e30bc9388c329d8f06bc7638163026e135a1d2c16300ea014c04d869f0f421cbc36786ab026e18ec2bd912f01960b3c0c883a5074e20ac10183bb010a08540488dfe9d0b1aec09b81af0c76) (ReplayFast.packedGroup 6 0xcc0cc8029062238e21cec005035e117c7208053023a046c14d81d309aa38fc003847500c1081e09b8207053f491c29d8410853b3af474d857d1d91081e06781370d7614ec1ad8661000a391c71e8e2d02be01e40028e31017a0e7209bc005035e0fbc1038137040e0fbc06781af2282467c0028e3d1c7638b422f8005035e3c0c71781911c0615dc2bf80791c6207bc05e8d9100a618ec31880991c8246340e7809b157a1a843c786c5227244fc0ff860f053a30cc24484832161081e0d7914107de033c0028e311c7a092c03c820704d616cc2948e4502be1b32103c30907ba033c0028e31017a38b40f78e3f00a60e041ae871f0f3e1a2c0928064829349dc8bf8e9a819f001470181af0c7616dc1038e350e1601f40a48025019e15f477483e90771033e10380cf04b63a82103c5b7035e081c923825d2282121a103c207000a06bc31d829f076a020487583b91c7600940a443b58b6e081c0d79141035e3bb4208429f8b6e1aec1038005035e014c31d8535073202041da83b90776009c01283010626445c71c8e471c5a46e4019837d07ca0d9438f87210e4e1e7c3d087590e3219e4364832f065a483c0028e030b1613e46c880530c6245e47178191233a478400a81f303d60a7c14e841f0ebd14d60d785b70d76450429a453b835e450229ac35b0cc200140298e471c5a38f42088539061249141b28e2b0e4e06340f587590d920752208c0052531081e0028e03035e02bc20892470a7614d4103453b815e16dc92384870c7602a40d78149004607842f285df06b61532243c0051c0606bc723920b23f9104600283ed015e02a470181af0c76104410384870292008c109853581aa15f490583eb1e19121e1f58e3a882302bc0d7920b000a02642db86bb035e45041ed80af015200147018e471c5a38f48fe8079248a133c1098e2b1baa062c05a927e875b3ac429c8e7284f30954739421b8a66391209bc48f228238ea069d1590d15033e00281af0c7638d4750807d232e052204cc16724023902002c0bb0009022e73e870b0c7617942ef85571dce14e46ae4005826e06bc069800507b60264045821b05ea45dc11083e5239a366489981ef019d086e298808b800a086c04592651b1e3bc2045c279011604dc31d83ab859e0c2e17e8bee843709e4045800507ba3cac00283e307ba034c09b82cf0756086c18543ab83fa192c31d86471e3e452411f8df704322a0a13cc0d3000a09e475d8e2107be117c7624279800a034c1ee83e31d7a086c762408b800a034c09b808b24c2088413c83e507c23004175c63b231d09e631d870b1d6201fc9188e9703de0bf44fc4221a32a3b22045c00501a606bc0088ea10116478c1cc83df05d63aaa045cf07044100461ed8f02800b034c09b867f000a004417a91770b4e022c70980cf80a6016431d85e50bbe279c51d8a370b4a07fc2be91ad1469022e0698005002245dc2d382f50cfe04dc0d7863b0bca177c0458d991ce607bc51d8a370b4a28d42ab835b0cfa478a045c1af000a02bc17b40118a620012007c26d05ed001633f80d3026e01d4029863b02ba0014923917f01361a7c3d086ab0d9e1cbc13c84110022003c3858ee721d63ba4704857d075a0eac00983bb040a085410c8deb018a0242007cd9b22fe057403a863b059e30bc4158141001e033c10182150432085c8e2808b0af615f429d830e8023104413c815d00ea014c33f80d3000a491c8bf809b0d3e1e84397869d0f3e1a5c09b863b00221c2c7638ee9010245241f48e4f1bd50046208827902ba01d4029867f01a60014923917f01361a843c787230d3e1e8436786ab026e18ec1678c2f186620ac0a08011001e033c10182150432085c04585a506c9022e7148dff1cde012c0454411800a491c74f8005248e3a8409b83a7855e0c3692f928c84f3057403a80530cfe034c002924722fe026c34f87a10d9e1aac135830d04f20fbc2d9848f0a523b9c8988ef484f309ac09b8075035e18ec167882b0282003c101821907de10442d980b104f214a40628dfb091e1b346f8430d84d6491c1f785b3091e14a475291311d5d00160ae867f026e01d4029863b090e1aec04d869d0d3e1a843cf87a10f1e1a2c35586cf0e5e1b1429a830d000a3b9c73e870b21d607bc774919d075a14a418290c51dc9001609b81fd1b361aec0ae80750c760b3c6178141001e080c10c91c5000a473c74b400582ba01d409b82cf0282001406681af00a607bc89f8f3100b90c3629a815d00ea014c24386bb01361a743cf868b0cfe0c347738e7d1d4207bc6ce807f0a521992186c53502ba01d402984870d76026c35187810eae04dc1868e9725663652186c53502ba01d402984870d76026c34e879f0dbe19fc09b863b03de364c03f830d0a520e9c51d863b0b4a30bc170827a874f19fc0f7807500a6026c34e879f0d1644bc78d83a7218a018478583871e59364e29a84870cfe04dc31d8eb123c60e64936830f0d4b199c954430d80fe026c34e879f0dbe0c340e7829b0316497c108821504e914d60ae807500a6121c35d809b0d421e3c362869f0f421b3c355869d0f3e1a2c33f835b0a6a1a941678e7d0e1607bc29c919c8d4b177c2f2855701a604dc03a863b185e30cc4158141185a003c06785a5040638a43528215043201346ff808b818a022a29ac4870d76)) (q (ReplayFast.packedGroup 6 0x3af431d82fd05d6030401e839b07f6138c209806a873718ec5f78bfb0c92191478f84cd09e62fc2175cea71d7a192c32392aa81170fbc007919f02c601d4002863b011636b47398e7701920b3c17e80bf103e2fdc5f783a1074612345f5809b1d1e1a74271879f09ca101c35a81890296053408e8e071bba0114034408b801e0fbc31d80d509c6075c062839b059e022c1ce803d05d60bf45fb83a117d6101c035439d800a18ec6e382fd17ee2fbc1d08beb07a6101c6de8be908be0de46e0408b801e03548cf83ef0c76138c0eb839b059e03140028db305d60e74045817f17ee0e842068bea873b0f7422f8eba811700146d98191059e01540b1807501150e6e31d83ef09c600146d78e9b1d520bf4175813d17ee0e845f5845f07a6101c7528ea306f22fa20ebc64b0c8e08fc93e918306b60b3c0eb86490c8e0bf48e58bf7237a0e848f7804117d60f6409490bc86b700149538da0861f1a8c04d40d5801e0354101803d05d612341038eda85d700f4175430b891a0bae04a8207825a47a2101c64b0c8e08fc93e82cf2306075c24692a71bed075e31d830a81ab001431d8daf1b66431c1d5408b8116026a04ac5e90bbe0af4186408b8d3e1e843678203042a45ca007c00f014a02ac0ad808b1c6a38f4716807900aa09542db92991c8e4914267820f04260f847158dd5042a006c01a8095016e026204ac0051b4a0ef48618e388117003c05580a5000a17942ef808b01aa36e42db80951d42084c01381d6812b03542db92050e161aec0078e7d241a3ba40028db90116056c04f857d0726025402a80051b7201d46f580b701361a7c3d086cf00d60814020821d1cb1035606a808b000a370c76a812d23cd075e2a790be81ab16dc045835b001e02ac052817101aa0e4c103801b007a084c0eb4207813e01aa0ebd27d03ae0c3c2bd925483af123493c40d5800a373c8638dc90af636bc26780d4832b001406ac14d1b41022e00780d51dd202b4314870b24ba1234045857d029a065206ac00f01aa02b43148f272376177c2f285570c7605c478f866724ce04f46b040d5801e02b431480ab014a17a42ef8171040e075c06a8213027e0af4186848d099e49e206ac0d51d55003e007807f04b60bac17ac0cb07d602c209fc0c7027d0bae007807f04b6489414fc0cb04f30fb405842078bbe17942ab80050c7636b46e78dc1218e1dcc6e4413f8036475a04cd17b010d003e2f285df001e026494c81631b2e3ba473e8ea10e16117c2be85571dce022c29c813f188d026613c8e35040e026213ccd97040f117c103421b800a36e41c9806b035f00fc01e91ee826f15f46514095807a01aa007c0950b6e4a6410d8279035e003c14f8393026e4a7a14fc45f06b64a648bc829f05ea3a24175805524c215ec2428393013604dc05b8df285eb0b3c22f863b07c215f441b8c2f091a064c3d0869f013602dc6fb8393026d0a7e1c9813724a909e62ef85e50aae06bc063829f1dd239f4773870b074a14e42be8278853f177c2f28557018e18ec167829f1d123c3479392670a72199c78f84e317ea0b8c2098b7b022201ba14fc2cf0bbe17942ab863b03ae138c14f857d188e471c749429f8bbe17942ab863b1d2e3c6c7968f3706fe14cc6168c47180e0e842038c1683af0b3c0eb857d189e199c8b241d78bbe17942ab8f1b1e6612340eb421b812a16dc1f6821a84f304f4623421b87d6086c7748f1f1e4e0b3c33392668437086c7788f33059e15f48b2421b8bbe17942ab848d1b36075c045857d0e15075e31d82cf0af630b474b85331e6d06be002863b0bca177c6d68db91b86373c167857d185e431c22f855713de370206aceb10bca177c7528557075a4a6a04acea70b6e3ac41f08e7300aa00146d780c71c5e003c8bc863b0bca177c04a80d5013602dc6f0807b007a04dc1c9854f238e4a6c75584e3080e023209bc03d2195035675883e11ce60154350878f0e46035422f8ea506120eb41b240d58d461e043ab8eb107c23aac2469280812b3ac42f285df01aa0fb41f583ad1d56155c94d400f801e09441278e7c801f09e475040058a7602540eb853b012a00140d7800f22ce38ba007c137000a38c471681ef0c76003c8758399012a380c2f285df04360bd42ab91b922de26ac8a4915e843714c404a400f8a7602540d79167012a06bc0078410840f0fec31441d7835e09a417d82ab000a38ca09bce670129033e1ed83dd091e3b9a04ac005012a14ec71a4095819e06bc09b8095248e05241cd815f0c7643ac002821b000a014c9008e3122f2391c05e83e501361a843c7872307d21a3c74640958c7604dc87580cf000a014c1038095012e02641f98e8d06020c4c9008e391c6238ec716852b006607bc0eb42078c7604dc8758005040e086e9008e3a840f033c09b9201233e081c1cc800500a6391c7188e2d23720f9405e81ef07d23a341898e3906fa3bec33b800b03a9081e31d90eb000a06bc02983f524c63a340128313222e38e47188e3b1c5a38bc019837d017a07bc030868b0f3e1b0410d919c826f04dc14f81370d76033c103853b000a391c2088e311c7a38ec716807907c20e7422f8098873b02f4029809b0d3a1a84351879f0f1e1e0434586df0d8a1d5c0f780bd00fe001422f8e410cce0e7401192a2873b01fc0028053073a4a1c02e8e2b0056) (q (ReplayFast.packedGroup 6 0x81a0d4d1890d9d064e271842f0949061612a8163059e44fc17786c50f1e1c2204dc00f246e003c179809b018e061403f920f0036044403341858136064c06381848327031c8b9800f02de097c063807b016200f42f485e50bce08cc8f4806b03520424014808d06ce0cc41904185819e47ba0a4c04121dd033e01f923c813700448a1800e811701f40b6829e802300146db400fa402003c923808b1c7a4a640088e3b07ba0c24067924722f238d40af80111c76015c71782511c6202fc04d86a10f1e1c8c17e826b0292065c8b581e0829338c49238e2f0c96191c715823b042e26840fb8e44819f022c00792470b6e4a6204ac02706ad022e007924722f202540458ee9237e3adc05f815d000a36e4923814904d600440678ee700ae0c2404d86a10f1e1c8c1f785b30a523bd41af837b223a3b92045c645012a003c92380050c8e022c6e18ebd1d4e0bac17e82cf073616f401e83fb0325022e0078095030a06bc0eb8185035e0324923864b0bae179432390c30a3e022c0cb81ca83af491c10183ed0327032431d806b00ce104c08784e2830b491c002863b1b5e36cc1ad82cf053a0bf40088bf717de37041d08beb1b9a10241e98be906f636f204ac00f248e00142eb85e50bbe191c12e80950b6e06146dc8ee91d421c2c2be81931dce153477a81e10a5a006c0cb90c31cb21484772850f1af906162db8095001e097492380050bae17942ef8647030a370c7538f27059e064c786854d1e460784296801b032e430c73185211dfa143c61f41858b6e0254007825d0bca177c0c281930a9a07840108171053d064e1f680c70c92191c1c9806b002e00f40218dd907b2137420c4185a48e386412e80050bae18ec2f286471b9e36bc1f0857d059e30bc0c987a10efa06146e085a91b9a14a40f090c5032e36f428f8da90a1e31020c2c3e1000a16a42968dcc812b00142ef85e7012a36e4063821b08c904fe04d86a30f021d5c2684095801e001404a8dc31daa04fc157922a812b003c923818504de075c7998eab055e02520ebd24703ae09be76d848d1d3e15ec77041d7891a0e9a0c2c00f244a00461fc848e801f004471e800f1c6a467c71881d71c6a38b40c283dd08be38ea0c2c079017e057c02a818483af003c0088e351c5a467c71880bf1c7a01e40af80551c8246340c2c09b0d3a1e7c36f923524d104de02190bc802300440078ee9237e3b3475b8e7d026e09bc0c283dd1b1d06160028db90192065472c818d030a0fec05f815d0492015403a81cf22d2075a13cc2670b65075e0028db90192057403a81d684df0fec31d8413044305c427141d7817e092402a80051b7206147358195808201aa0c2c0051b7207a403580411cb104de0ae80051b7201d477883df019204dc03f8267245a084c1c9801b025a01a209bc0051b72032475b80bf00aa092404d86a10f1e1b147508ef503e24674735853300820e747734095859e04da045c23b22e50046008800f0116025475e82fd03ae05c478f4095811605c40078011000a06546d98e7704423b2476280550129022e0078011233e058c03a80050c76022c6e18e891d7a3c9c02a82fd017e061403f81d71e3e4a9404183ed09c60c2c35c87810d46479404d41d79e4e18ec3338c89027a2fea0c2cebd05fa00146e1826f1d4e0bac167807b018209e41cd408b801e00440458185032a075c03f919f02c601d4002863b05fa02fc1868e971b5a47341f684e306161ae43c086a30136117c8d1430d817e0bf403f816300ea18ec02a830d07c2026c34e879f0d6a0e941f6830b09c50e960b18075017e01541f0809b0d421e3c391800508be46646e0430d80aa02fc17e807f02c601d4002863b1b9e0fb4271830b0d721e04351809b07ba4932185c4e5018200f40c4811d011a101c03441d78996467c05f924302c601d402a814d1bfe0f8404d86a10a6e452a0cac00f002218ec0ca81d705fa0c2c74b91cd1d1e123442680948617030401e830b02c601d405f8055233e0f8404d86a10f1e1c8c04a839d07c201548cc8f12861700f41858f3283af001431d8dcf218e1a946e44195832a0bf40eb925500aa21843338e8e83af49541f0809524f106168cf80051b6639dc1108ec900aa02547628185000a36cc01e82071d69061602a816300ea379405b809b0d421e3c391845f2335035603f864b0c8e45741074095a33e058c03a863b091a199c04a8c89025a26140c3818509a6026c90f87568117003c008826f0116035414e81d700f6030413c41d7801e075a14ec0051b9e36bc2be82cf07ed022e8cf863b053a39dc74d924904423b2441b8c4f185e2fdc33382e303263b143d086c308be478475d40118116099c03f82130332062c1078215001e467c0b18075061a3a2475e8e6300aa07a417e80bf2276438c008430d801e022c03f8267041e084c0cc8215074a02b42d98171013e006c8cf816300ea17942ef830d0756154c1c9810f00d10eae0028dc907be0eb2186cec5091a046418643a58c8e192c03f8267041e084c0cc8243042a00448cf816300ea0eac1d283ad800a36b405f91db00aa0bf489d43ab800a36cc1d2c0c123f5022e007808b074a3a24753819100aa3af417e80bf21c607c479143a5811605c406a439d872601aa1adc64b0c8e08fc0028daf06b636ca045c00f01163a9c16780051b86) (ReplayFast.packedGroup 6 0x23663f286b111a92346142867b0525230632185209017130421484528fcb23443c988d9243a202c3f288c091a3202c460914511a227be2c589ee91671cfc3b085130b9a1112438c4b906560f1a405c80b10e1225621483a685af0b8416b4885868e0e9a438c88510e223643028da1116611cc31248859b4222cc44288d90c0a189423488951b5f0d046d6c427075936862098da09b530a1417182a29b43236430288711b4218922c2c4d30c5a161218ac5eb090a107c027831506a13686442846d112a365e26288a7884e114a442cd97110a12ec44a47e58ace1f92442cda1114e10a46cb84a911b2181425e88851016188c1d586fb068e21c42b288c090171e4c37f880a9b4b0d1c1dc4da18962365a6cec7011b3743d49094d99899611626cbc0e700ea01cc0ac86af0dfa202a6cac3230755364e28080289b23133424a4d8f8c861e6c3124d5d8c0a1892651c795088e170c3124c478a0213fc0144c2f885e1162405c07500ee202a616c27d1da5207e256881e982f03dc0ac4c078c5a134a600c5230b7e189255ec7a3050e1bf416c4833a44e1882405c83310162a0e14382d8946b066410649ef80f201dc41b49e7a44e1892430c7010f2a1892426c3ed082e02c241bc4f90b09207e20e84968f67015439391a7228e46ac00581d48f5f01e41f086968f5b00640e247ab898611523d4c04901191e9e02581ca8f4b0d7c3d0c0d300c11e7e2ff81ca8f2f00cc05e81fb071201823c7c0b9077a00dc043478d877a00dc04c478981a6017a3c3c03d0119126e0b480df0285039624d80e48f0b10bc25f84d908a11c6e098811a8a8b085c38d453f8a7e15142f845078a0e17c23c1d14d03a91e0638b83508efb0fac1ba477b884e0eaa3bbc6ed052d1dce0b8811a8e1f1c3c17f477182aa3ed23b7c12d23da0064033412f807e04ba2ddc4ab09a1052609681488b7316ec2dc865e8edb02bc20c476b8992197a3aec1730eb91a760c782050d3a06fa3b2c4270df51d8e0278350843705bc10d475f849214bc2d4475d84da43423adc28705a51d6626484528eaf0a4c3a9c6eb0e220bfa3a5c19d03951d0e1f5841887ab03141ea808c839b073401383528e7709242978739a1ca0752097c12f00cd0b4616890b08e6f06740e64733a29a0762397c4cf0dd11cb606b811a8e5713dc857472384da08f61fc80b0847308f432d82388e430e4c0ca471fa1b21462047c0c507a6023a38ec31106a91c6e123818f2382081238bc317062a17c238ac26d05f11c3637a86e88d3b1a74368470b825603f2383c61b05791be68d2835e813301cc04c41cf80aa073a336c6330cd91b3603c86cc8cef015c33b418580aa0612379c077247d1b86125926889af0f9c26b46dd80ae478236bc633236d1b3e31990a48d9317f486f46c58096439a245c07309151b0612791b28d7f18e48e446bd8c7247fa35dc04b03891ae631991228d6b18cc882406180a6018202ec05300b9018e029806280bf014c02f406580a601922c3c6350b0d161631a85848b0718d42c145818c6a160224ac6370929124631b84908a2f17dc28b45198bee14620e9c05503a5021e0398086840b01dc102414180ea05021b0c05706c10d7e02b835e875301e41d4435d80ae0d721b2c05706c90d8e02b836283ab01540ea42978bf60a5a14ac5fb05290a662fd8298889717e422544498bf21122223c5f9088d0a4e2fd8292841301dc10446238bea188a334c6330cd10b4e31c82d2892f18dc24b44938c6e124a359c637214d0b6631c82d885af18e416b42d58c720b52313c5f50c4d11162fc84448cd718cc335466f8c6619ba28dc5f70a35144e2fb85128a2b17dc28a46b18bfa434a355c7970f191a963cb86f88d471e5c3b1451f8f4e147a350c7a70e651a7e3d386d6894f1e3c253469d8f1e1afa34bc79f0dc11a3e3cf877a8d031e7c396467f8e2e1c5233ec7170e0d19ee38b86f28cf31c5c36e46658e2e1aca330c75d0eb519163ae87528c871d743a146318eba1ce2317c75d0d6118b63c387768c571e1c3b546118f0e1cda2f3c7870e55175e3c38764899f1ecc26745d38f661dc2212c70d0849169e38687848aff1c343b7457b8e1a1c7229dc7590f0514de3ac876c8a6b1e043ab45318f021d2a295c7810d7112963d084a48a4f1e8438d45258f421af2291c7af0c8514863d686428a3f1e9432144d38f56190a268c7a90c85133e3c485d2884b1cec21240158d020052253c67b0029129633c801483b301540ec44a3818200f403344a18bf6481a24fc6132225082e03f820a891f17f431744898bfa433a243c04b21d90ec604083b0812701ec049408f80f6023a242c5ff0a410ece04083b2876f02041db421380fe084a106c07f0419083e03f820e842301fc10844538c02114a22cc63b0941115e31d84a288ab18ec25244518c76127a046c07b0119024603d8090883f17fc28f44118bfe149a1fbc5ff0a450ee62ff8524876b180422c43ad8c0211521d5c60108a10e9e3008456874b17f4316439b8bfa18aa072c07d01c9050e03e8142828f01f40a343678c76129a04dc3990135001600291d086b7184488543318082432a186c0051b8d0c2e0028dc285df00146de42eb800a36ca14ec0051b7109be0028dcc843709b48fd420783de49a2101c14d02963e7a0ebc24b017e0bf413a41af807a))))) (q (q (q (ReplayFast.packedGroup 6 0x391e3008f1e86c70f941b14d9189563642379c2510de51b8605f86e089af059c26b46dd84a61b72367c5f50d9d38f60b691769be7162c6f94e3b85c61ad238ac1730e2938be062808c891702d42454e2d80ea18ec03c8e3d21d638ec03b8e2f248e38b49318e470bca177c8da50b78bea42da774c6391dd103960b680e487ab01141ea51bb8a7219da8dcc07500ee2a0a8dbc0a10146083401383b2a36b14e42ab87e4a367039c14c51af885236f28d6c25d03c946a60118019039546960cb81e2a34717b42a947a586060d82048c0c50121075e10b81d68cef1e9433b51a1809604128cfd08f212a15f4837519d865637ca8cdc4c508a546668cc84ad097225b28ccc4b112e9465e30c84fd0a99465659080f719711e1e1958329140d0306060878681ff00fc06b812901fd464e0cc81c8a32310a422c518f82da041a8c6c5f10e2e462e2828028a3130694109416b82d609948fa5185803a03f28c1c6170a9946062c885129e47181c27b8f230c4542c614290b0a2ff13dc2ac86230f261d843c5863d0a253cde29c8f36a2fb12b420e8444a2f719a485186249f5b06347d6517981ce365a8bbc49d222938a60e283b88dab48cc36a8e289f6f05540a58fb6a2e70e2477c516f8f0a44528b5c5eb074d45a626483b4810f087c04351658f32189a04cc2570131457e0ff909ca2bb19ec14c514d8c46452e8878294a29306440e751438b2606f414c8eb50a35450612791aea27f37ec90e4fad83d23eb289dc4271b790c2e7208eae8137026c1854e9b895a3a6a760cec1242544d6264877aa267171414a51318f2644be3758eaea2473f9c0a68f9ca22f13e42c58514a22713f42424f799ef23daa882c7af0d15155637582988aa315542f08550a1df13244534fb382aa052c7d943598bfe0d62876c427110b132444250e78c0a19a2872c2e12221438e3c990df8dd60a4a869c1bb09413b1e76386269e7705540a58f3a8f4b004c00387a4a1a3165c20f50cf8066017c865c32f0a4e1a32863c4ab0cd9430e345915906b91d5e14287568e5f1cbc14950bd9d6a0a4a85dd28304ed42b6309910aa14f0b8c35a90a585fe19fc3de4f7983d23de27a2c5331e893d660f88f589fc71d149094fdd83de07ac81f4fb58b3e10427d8c4fd0aa5207632b881c9f5b09240e746778cee07527d5c18d1e6f095c0ea4731807a030403445a987f20dd229dc1a103bd0ea61d485a90a761cc2799c48d02813cb624e90c89e57134c316858092f33cac07780f712f13cae48f80f1167d3c9e20683529e471e4c3b085129e3f109c78ec61b0be13c6e1948f1789f2144a74fc5c30b8a3a7a789c4fd083d3686242841f009e3682788c595010a3c36269861107913c2e30d84649e0f0cd41a280289e07164c0db827304493bf602480929deb17ec7524ef189fa0dbc2a94eed86820e5a3c1c78300c13ba631988409dcb17d423984b713cd3b8630784fb2161069e25985f905160ba40d34edb8612455276ac02103bd3b4e32184449d933f840a68f969d8f1e4c37592129d8b0a54760c67b0f3a189275ec4bd096221fa75dc07b002e01fc01081cb04813ade28a8eb58bae1bba758c28501de0a52757c28505293aae87a84a09d5304bc3894ea78bea0ba43674ea58dda1282751c7930dd61282750c4f90a291c4e389814d0e2601ec03f814b1f25328e25985f508d21484268864319453a6e20e84469007020403e84c11d351f1640187bf01ee1f12401c0f101de200a74fc447052a1d1633d87449d3710a422a4e97802e00840e24e93805a0172735c07b00fa3f6c0aa8faa903b1e7c12047038c5a1c0a40bc4d30bae144a389c07b00fe01f47d681551fb90bc617887131cd6207417088169d1f13f42f84e8984823a1600b80210395301e60385829cfb18e428f41a78c72069a71fce3f20390bc605280a705e2007c08d807b1c7204ac71f807d203938e603d807d0fdf1fbc71c4e738c1239ca73bc6ff0ded39ae16f8e6a9cdf39bc1514e418cf63902739c2a30c4a39be343879c9cd70ba44324e67850e435a731c08100fa397e21784549cb300b402f92410915394e304828b052a1c3415146858d0a111a727c0f70ff1392e46084449c8b408c0a68fd48e271c4c4114e418f3a188a71ccfe302aa3ec23f7c14b029a3e62389c8150faa1fe471c8841050a01ec03f860d05461bdc35286eb0e260a4c17f81ab036a09c411c87ee9c7f05347e74e3985c6210271ac263033e0782719c38903f2143c5074e3184ba44a2715ca2714320c9c50441a78b1e07fc3d186fd05a506960d281a70be138a603b8247242d38861f083090a720d921b1c53906c538661d98e811c27130c6174e0983f6417a703c25502ce46aa701c16b028537fe02080689bf71ec43c84df7a15a188a6f9c4f90a3137c6160839a8f431e841b14deb8096040a6f2c57d075116ae2be85aa9bc301fc13280b09bbb12943464dd9809e00a26eac5030c3217c20d4c24704ea06a49194dcf87ca14b41af4db987e236e26e6d0f50e25372617490a12146440a6e3c08d047d0bee12f82fa9b8713dc28a46618cc21eea6e0c4c50cbd36f626283aa820f03640a14101820e006408048d98bd6107a46ac4290df51f963f288d50ce223626dcc31906e936de351877486b3165c32f434f869e00741ac4db38ce2197a6d0c31306a1) (ReplayFast.packedGroup 6 0x2cd286bc5fb21ad4dee31b8635190930063ce8c00a4cf499c1ec53798f461d348545377868e4dd618983b295674dd42c6858f15654dd656d85951a394dce9b9858d0b1e2ac29b9cad90b2a346a852d0a50cd54dc60da8292a6df09ac2a952358b3a48d29b6c6330c6e35929b5c1b525954da6304927aa60318dc980536786260eda9b2c6050c122f9286fd0af0f26173c86f53638b8a42f29b0c0e7114d4d7e2cb8410a6af164c9ab535d837a06ec4d3535b84ba16f29acd359095e12ac68553599aa212d46805357837a23429aac6190a0a17c29a9c4c907554d460de81bb135d4d3e6bd818319494d3625b84b11aa14d2e25b84b116914d261428ec4a68f17d44f353458aca27d2419c5f510654d0e0c18c94a66743d43518297266614629a0c4c108520eac405933f862601341a9533d81ce3aba99dc42909820eaa99cc5971e25346630286071a314cde28081c109094cd60da8a3ca5bb4b746f9518d8c2e463297ac58b25e94cce19180e7074d4cc625b8b5a89d712f425b8d0a89cf13ac17190a10f22139c0a286b4a65712dc995532f81ce202a98ed31d1d5d4cb625b84bd18d14cae25e8d04a65318648c65327896e12f46865325896e12f45975323897a2cc2990c4c108524c7e027804b074d4c760738452a6374b5c58c4e298b2e38a2468c5fb11a1349669284af19e14c6669584af19ed4c5e2c6858b19dd4c562c7851e9a4312c425b8d208d071a0c311531385c61d5a6fbc58b1bee3c5a769c5930a3d1d9e7698766934306f40dd89a0a623436478b4ca381ee328a97fc67b25fd4c3e233832908894c363da9302a61712b425c8d02a613013c1aa53078ac228c2982c58f0a414c0e2d2860b0cd14c0620e8e4aa5ff171414952fd81e648b297dd2d5192d4be60a883c6a5ef11a45e752f58b1e2a42962c4bb25894bce0788924a5e3178c2f6854ca5df0fa48ea45378a6e1c9a4d8c1bb13614bb62a8850524554bae2c5858f14d54ba62348b569dcb163c7724d93882212141a58d92a5cf12dc69752e58b1e181477252e3844a055414c52e183062ad296fc4b718e94b7675a8298a5b734d40c18c7ea5b30d6c5ab52d783062d72747c61b1d1d392e2fc8e4aa1c7438c85044438c4a1e4c3b086eb1be6110c14c52d5830635aa969c299052a17442e284490a1e188a968c61706de1192589cb1316314b3e0c1817b12394a0e3039282a59b06f4965c285052545768ae8522a593134c3168580a58f06ac88952c5a56a35ba95dc58b25754b0e58b92c183062d6a714c027003a38a22c0c4fb0b4a160295fc58f0b1a298a95ec0cb05010f1631883c491a323442914aafa57a164c2c88aaea57b2b342ca8d10a577163c2c68aaaa57319d427952b7810a148431883c69c530c7c1898e28a56b11a493e4ced897612dc25e8ceca567011c0464cf5897a33d2958c4bd18c94abe25e8cf2a5270a1494952ad84e216f2955ceb5052d4aa60dd8a02a54f1d9c3b4867b0c864a6c14b52a584e208ea951c46924594a7e0238e2e96271694589529d8b4a493294dc5d108914a662c6858b1a094a5e2c6858b1a254a560d58083048149a607b8e9f24d14a4e0d58292a51f31b40c18d08a51b2e140c18bac9fdb3fb40a68fa6a51731bc0c18d0aa47f0fa491f83b2a5132cbc943c18316114a161f483b2a507156431152818de219ec32185230b92112293fc5911e45487e29185210cf6190c90f51c9a392112293ec0f7245949ee2fd89e68b0b16342c248c19182112a916ce9f245949e62ed85d508c949de18c83f1076549d62c5851ea4e72edc1718d2aa4e3436428a50e3850a438a795c63509f2162c795526f8c2e17c2936c56b0abe291a4c3c18302f6261a935c28516f9498e264842724c549a69128624a4b7132492d526788023a02932c5c32205498e1e583aaa4c317d42fb8b60a4bf33340c18c5aa4bb32640c18d6ca4b70d1c1d55259819201aa92bc0e72425495620580b0906f162c41b52518ace295a927c2cb1ca9493630682e30cd5492630b8464a48743fc3ad52418c72399e2fd8e66a1f30b8490e90f90eb5443e909910f243948fe18f8313083d479e8f387b6a47b11a42368cd0a46f17ac2f08464a46b0cfc78952338646107a918c169227948b631284478f261bac39f8446a3c318cc8f051338a3e13443c990f52266188a913c8c10891161627d8584a44b15543c95223886617c290fd21f0ba2477a90fc0f70891483e02781caa41b159489f520b830634c26d9c5fd1b65482600e81caa40f2c440c18b5496b3060c5ac520588d2112a901ca8321fe12826fdcdfb0c4947fe27d85a50b0d47f61708c42a3eb19ec14a5131a26242828a5c28501ee452c85051ef869647a60e183b8a3cf1e5490e51e58bea17e45a251e3a1ea3aba8f0c51f0f2648728efc0f70529161631a8584a3b70b8435f51d788ce11a466d51d18c0a42ba8e7c7930c41473607b8298a39705f44a951c78bee18d42c591c6888f111c8e4c5d105292af631c8abca38f13e42c251c58c6618144f351c1a44e189a8dfc2c31dad46f62338469164d46d6319919d8c6a2daa8bbc46908d6248a1d4c3e107513c4625e8f109b9318346e4471b82e21c6a799c3f51c313c8e2ac8f22903b194c40e4e0780aa381a39dc1f10e75021e2c5919c806b00d40434f1f82ca3cca78dc58b1e35)) (q (ReplayFast.packedGroup 6 0x12bc268547181ee484aa37c0ef1d8948f691e8cbd08e634c2a36c4cd0d6951ae021806c87b301ec04083d8a8d301f40408454a8cf41dca04546586e6518e2d79182a8c309ac2de545f868e107a980c4ff0676107a62ec411090a13fc1a84aff8abe2bfa436c4ad26011f1e62e85a518bd1f0e3e3847308ee1f0a3e3c7c708f221b22a3c5470be1517620e8448a8b7132c279417382e60bda9c6c6190aa54e169c2938ca8b30edc0075425a84a32923b6c0a10ed9515e8ea800ea8ab140496353bb8c364eeaa29cb3d22fa2d22a28c241048609f4109422383fe088aa27c56118b9513626c8c2ea31b411c7eb821d20dd45d6213918c85d745d4175544b850e50faa24d1792425508e0da9422a88f13642794c4f8c7218d462754458b2a163c60c54438b2a163c636522383fa1d6a820c617244540ee17093889f7b3ef48208219207550b6040942ca88319442de543f85c20b526d0c3b309fe3682a1ec2bd28770444165543985be2bcaa1bc56b0abe294a78ec42f1e39115e0c984569c5338a41d953bf813e4efaa1ac04f083d50ce9ca846908da50c666793c38ac228320cdc5ed03364f0aa17c16901be046a3d6c0230f5950b61898028a82b5054601846d184150562349414a85740140a59022a853099410954279d1a003a18ec31d07614e169c28473283947962fd91e49b5318346d4542598a20b7c5f35423a712373425054218bea25942c791e0a83f4eac22a470da5961c346d4541d97322e742348ba4a82350442de4e6f8c0a39bc6ae541b83fe490a9fdc61920ee17c29c1d3fb2705506659490e3174d505e1708b70a81f15f41d4529199c6158450b4fdda81e4a444e64f739ee63d6c7ee9032a82b11cc5ff541398fa0b8461254098c36488a4f3c5f52702279a83bc28d20ed023e024808e88cf2a8c563846715753dcea048f72a8230fbc20c5077851e00a2831c3ed08313e1683b8f8503de418aa07c2e305d22782a06c26b03c1257e4af895d08ee32da4afc47108d2257a9e0c605278145ee302917aa72712cc376c4a10b1a1bb252bc56114ad4e0e5fc82e9172511d69c9938308ea34caa05c58d18d12c4e5898b14a81307d40f48f66a80f3e0483a81ef20bd501678394038c3610cc14785f0a803157c4dc5391a80650049c84abd8bf62af29c6d38d17814e1e9c38c6118fa119c6485387a70e11b42348c58a80733a46a484671af55006236846919a94ffe17082d29ee741347ee8f7285230a4438b53fd97da0ba45c353fb85c60b845bf53f9990e133464853f781b603742f85319a63241340f98f72864310c4190524389420b8492153f5850e0a145bb4ea39d4648729e7d3cf24994fce0e890f28eaf0b7c3ab531983e207ec7b351e7a3ce439a985d30b26314fc69f8846d08e2241a9f8ca9908f2242a4b2d3f108da11c44b253f1997a11e44be472f8c121cba9f7c32926214fb620e84ad081d4fae30b854e8ee71dcc23253e9967212bc5a953e7899638ea9f2c6190a9d4f8e31986351a8d4ee617182fe9e470c8c791440fa7721e8a1ffc40f07fe02c2986c51f26194aae14293e29be706f49558df2a7c74f8c22953798c6a12bc9bc53e381ce435a9b1d3630a294f8630b85f12317140c8c553d98b1618d42fb81bd09a243d435193d8a7bf11c447b41cd809e07329e8c5d1092545962c993d09bf718146fd4d95a2ca1452397c1bd0b2617dc397841b037a0a1414986ef0bae365428c53d18bee06f426886a321ea0a6414980e70b9e4f441d353dd809e1cda9edc5930b162b628b2c5d722c94b762b389d28dab091c36a44438ab2159c51f443d888610f421f92dca7b337cc2208298906f45141cc8836a7af4ee4374472f850a1cba9eaca1b095e28c24d8c1bd136229c29e9c5c30d654f461918518a79f44049654db38b3236ca750c1bb1d414f3615f839aa62318d498853cb836e23a2750d2cb1d6a3a8255fc6370c6a2afa85ed0bd1d41495631b86351aad14f60e8853c87fb0ff492a53c9a59606d452452bb86461dea1e1c3a107852abe95d8aae810f18d42fc90d9010d4f1e0228102a78b09ac29d53c3883e013c0e253058c6a4c129e0c625214619aa23ac475197d4efe0568418a38b17d48e253bd87e647529ddc4310be14ee63a6849299ff18dc31a8cfea76f06d451d53b59e0e107a1d2c2bf0749447e027911f06a14ece10e83c6a76312d42598b2aa75f18cc31a8d8ca75b147c3da866ea7570fcc1d953a98c6a147a9d0c4fd27414e9e8c193a584d6077a9d1c28521ad4bf623892fc87ef13f41fb53a186de460a9cfc59722254df60d592c78b2e121295fc597258d2a9e55385950b1a2ae2553ccf30b1e2a9a536d2bf26fa29b29cec41d0d6542a620e90a8a737006c01383509d1f17fc747536d8c6a4db29cccc010cf60a4c2e585c513cd2aa69cc858d0b1e2aa29cccd090b2a2b129cad3950abe15845045393a7264e0a9cbc46908da11c44af5395997615ac5144d278c6e18d4693539388d611bc66953919a6a11cc660538f9a6a11dc4c0538d97aa119c5d2538b850a18241505387a70e31d29c4c27305fd46f68de8b2716b6119c5a251bda71246f42398b1ca7132c7c2368b3ca70f11cc62a5385977211b45ce5383931a259c233897ea40b12cc90253818c0a18243038be2a6ff18dc31a8b4ea38317d48e0537d8b2a) (q (ReplayFast.packedGroup 6 0x17148fa54c3896e12ec61047ab804a10d43d594c308a1547632094f78ace53daa8dc4b10976307aa8cc4b1096e30a2a8bc4b71aa5545625b84b1190147a62cf834d23d1030e12080c30119544e28081c11b490a2614480eb0529544625b851eaa132d141958b36a1bf164486f535d8c123904965533585863b728bfc9c116aa06dc5345051a6ba4cd45614de78b9e0a4a166c2cd01ce379c0988f798bfa04441614de7859a230c0968edc92bb05546f34747a2b21d1a166c12105991cae2ff86011a5a28940dd8b3c859b0b342fe8601087725fc07b8922859b230c2ff85fd0c021cac48c9177123e2474220843b087e11b448a892520a2181426584d912365424490921d227e45fc3c9874f12220b34249472b9186544407b860111e606ec32a951306461cac4bd950912ba11cc1938f79081a25aa395c6010e56162c4be55138c0226043028df712f954462ff860112f141462ea85db26221192069c0d3293510962c99050860f0c1c00ac4250029543e06283d30f514c461c78f04a3af13742794d6d8b164c42233c5fd0c0246f42ff8467037a34ec8eb8d6caa1b33348eb8cb8aa1717fc300871caa0b34bc23b897a9dab11a42388988918754144618ed508da54142ff950b01ee270ca8485591389542e07b89b89dab230ca8285fd01ee271a461d505118615742b385692a163b54a8695098baa17641b7854d0bb611941fd81710aa616c420a9508aa1b17f44ca80f316c93b56a82855d0ace15a4a8585fd0806105476a80f716c93b562ec85d506de15342a98111021e3b52a85c5fd01ee2c9a9b7c5b10b793b562d88ed4918754142ff85fd118611b49b748c3aa0a17fc2fe88c326df03dc5b048c38ac2230c9b7836f2a154dbe2ff86012329230e2ff8601232a176c2ea846502e2176420a83ed11864dbca85c5ff0bfa180420994b2918717fc2ec85d52a1202c42a988c2aa1318040588ed502221f12a82c5ff0bb217542fe86010bb65434a8588931a7615842b58d3719725414a84550b8bb217542fe86010bb615742b385691a822274a858cbeaa1b17fc2ec85d50bfa18042ed8a270fbe28b42b28559141228a4a85c36f2a131534232817107f616c4a83c415016154162ff860119720dbc69b460f83763a8a29ec60f0a794a9616f909d05fe07f495255038976435a858c63509f242c2a80c639217153fe134853aa9fb4fdc01454fb8f56473e8c78450a0a306f486f4f799ef211b482848b39166473a9b7d36f0a99024e0228092a9d753ac45354f986de1532a7bc1bb21bd519e2cf8484a0a30eac4bb5035a8ce00a27bcc46d084e25da7afd0351ef23d7a81ad03503de07ac8215035a06a07d48284f6b83ee07a47b554f5832e1e9aa79c6590cba08faa78d4270626003a385c427114e1c2c1d554ef8c0a37daa76cd97098a53ae02683aaa9d30ba414582d2a9cf1674208507981b2037422c4faf82aa3eba64fd0790a66414a5c7cc9f17ea0ba45c751bb87ca46ea865c033060a0ef486594e5816a0182a71c2670425538630781d128fd40fe81f904720ea07a482f503fa07e07dc0f6904ca07f40fc0f89032a7a713340a2874d27a619a2a6fc327230153762fc84bb0a3d4046299853920213f6e7ed8f909c9f393c41454db803a01aaa6ccfa1029a3faa7edc14d1fb551d67cd8f911f3a0f940c6830306f251d27d7c14b1f5d535e52589c7037a26baa6ac1b5036e2d82a69d4d315da06d453d54d3837606dc52d4ed59daa02c2a66c03129990ac60fd8064834307940f082b10341534601180fc8e17035c026870aa99f120488a54cd83ea0172a65d34108a9532618483dd06bd531e016805ea6eb0fa49ba54bf803252faa62c28b05a9530e0b68142a9831b9c37041a9831e085c0d454bf804a0d4a148c027004a0a42a5ec24704f552ee02081cb038a52e62cf841ea18305c486054b7833e098c0ef54b5a25601040508066820700fc08154b39ad234dc2348d7ea9631ecc1af800d801a004c0e74959a962324c0be8958a963060c0bd898ea6c7015415250dfa1be17049b150dfa1be188a395c6070e5552be07b84bb245942ee05e90bb00c152b62508a80955b268c8568ab10ac2159c2b58aad15562a5c8f9c36f0c2e13f499c939f068a47cc2a946738ce61ac2486c50306e2154a18fc5eb08b2115418f93aa8f731ee44868469121552ae55d8ac708d6243a3dcc47708e22ad2315c62b0f7152a6258851ea94f17d425e91e0a94b013ca1650fba1f6124a386c60d0e19528e29c852f21154a5e94b8d830b22346aa50c1a103c5527e03f807b04721f42a4ec07f04c602c2a4dc3dd06120d72a4cc0df1c79525e06283e9079a023400e83b0a917522c388519189824642a4ac0bd00c1524e25992a2a25f444489787b4a9234404909548f858641f2a46c2df2909522e37f9484a91303dc7575487850a51baa42c28705a951be23b946ea9070d0486854818976112a6eecddd00c11a163428620a8ff0a2c16f82a0a8fb165ca3dc3411e25348625d8d20a3df16848f74f178b163c5a6d2c59d1b4900d605c8034a89b12fca2653378b3e4cda627c633189d49862fd9260a8f3185433993cca8ef43ac00750b18bf642c2770c6351dc1486e2fa921aa2ff17dc8bf54758a721be479b4ed3881a0eca330c5f71da513b62768661220523062fc88c0a8e7) (ReplayFast.packedGroup 6 0x210ca3e884a8fa3020403e82e105ae19ac2be90268f9b42a440f87e105c20b5c2be866a8ee316349bc45d3825e15843f482030abe1f6c20487dd0742163438986370bea1e8c2e985810fd90d9e213926e82a304bc1b385670fa604bc1b3856700fe1fa404e80a702a20a04010801703921f442b287cd0406020403d81bd1f7a0e84204883e8e2712043b841518e2605423f1c5f521711c4e097821506ce159c10184810bea005c01081cb293e09c43b887e90faa162c389436790ae20c440487e3002e00840e5820300f601fc1b394230fe208e4138813d29160bfa3fcc825246a20d23f0c84510b248d442147df9052393ca2e4713aa020d9e09782e10fda159c4674203803e005c1018105025e200c3ef88030406039c402871310fe1dc409785f5115a18d42c68367035645721b3c597100604bc9cf841111520d041b34713825e0f6420488a50aca21aa101c203025e1c4c3efc8a50ace1f82389c203100a04bc38987df1b2e36bc451847310d51f7e03d807d11011c4e09785f5115a1dc443a888e86cf157c4354203825e200c43e83670fbe203438982030aee15f440986350ffa17d434487f890eb03dc44147df90ea04bc03e880310fa17d43ef80f7256a220ca2688b68fbf04bc3ef8561112d21d609788030bea4e7c0d588750c6a21f43898203110615dc07b8ea5105121d6097880310fa226c95a9269116e11b4209887486cf200c0978367112203dc4494891912204ba3fcc6050cd60b843fc4891912220221b3c89d04061c4c401887d025e15dc2be83671127224c2b387de86cf18d42fa808100fa537429087b50c86398c217944d09860d9c26590e7111a233c45f832b240922ee07b950287b316741ec489d825e231c2b387e882a3054409748918ace1f4a440cfb729b121f625d84bd096e21f420688908ee312dc2588ebd081a228a101c08100f601f410187711101220e44087130152029c03d807d0c6a15f42bb8fed09a243d414c81ab273e16ca440c08100f601f41018fe887b313241a383d8905720ac41383a1107521be4378881095621fa437c4af096a228a41fc12f1106159c3ee47cd825e21bc2b387da878b07149cf415190ae159c3ec412fa15a04bc3e683c502fa22ea097c0a9078a04bc40180a509c642b446f812f078a054440188af11160e8445d808100fa20fc09e889d2059232e054809d0831227626688e48ea70d043bd4151825e0f1485688bb100622bc25588e5099a109c088925b1036237c46592610c1a162c33682e310bd04be85683c5010201f40a8812f0996547a097d0ad11be04bc1e2815108ae130c3a944578c7602a4052808100fa115a3a9c8bb11ca18cc44e84b30bf2222c2c6875306de4c3446b4753813a1d0a0a8c8df1176239405480a5115e138c44e84cd0c6617e4040807d02a220fc09e902d0aee4fb20a8c07b003e005c03f807d20323f240a881051ff10f16339840d11160f1425c84af1e9d0f163a987f5081a222c46f807d289a22bc1d0858d102217ec04283c526091d4e206888b11be01f4a2688e510be163445784af107e0b843a94ea98bee3caa735c1df0a9d21de17091188f9300b42b794e50afe1a523a9c8110c7217ec03d807f2a023a9413881ab04711bb6174901c825f42b4097439b8ca21ac215fc64f21ed054e0f981fb03f240c209cc3dd1db504be41f87eb025e07e40fd885f1022128437587110272054c8ed88e482a70b3c17f4139a486239209ac13502724552097c0a700420bc47ae815303c23ba488688d70fd620fc2b1887708260afc097903f0356237c40885fb081213ac376888a857f0bc47ae8153221a235c3f58021014e07847bb8f6b1e7d054e7ae82f102a618547ab867107360afc3a9885902f61f223a9c017003e03f401080a703c239aa0a9c83f02a61fac1388f5d10be029c4088ea911ae00840f0807d1dda415c81081ed059e1d4c2504eed8152029c29685330b6641820a9c7eb1eba054c05388d70ac621dc01081e1003e005c0978f451dda04127b1c1ab1d493d167ae88d71cd701ec03e8f3b1e8a3eca097c09d00f601f40978fb30a6639ac0a58fda9d533d7446b8021014e078404e807f1ec63aa4825853320d93d760a98f5d273e06ac1ad8f3f814e029417b807b107e2394408885f05c2476c0a68f3e9ec73dc42998f629f673ecc8914f779eee14cc7b24f5da23a4ce20a9c15305e13d662f191a29e833e3c2878f9a82a73d040a98f578c2a027400b83a500cd3d3ea90889c82a7548c46f87eb11ca232c03d807f107e217c1708e8502a608e43fa8273036e07fc81c415390be1fac138883f11be162c2fb807b102206ec7dd81530d7d3d067ab80a7014a3d0446d883505ee216417080a7002e00840f087e703963da40f68f5c9e833d5c7a085331eb2157405380a500420bdc0f087ed0faa3d3c7b44f59814e029401088cf10620bdc42b82e103c23da27aacf591ea93d5e7ab9523814e029417b4f5786b63d5a7a7c0170042072c03f807d05c2215c3fe87d903763d3a0a9c1532a013d5e40888cb002e01fc010807d107e1fac0e581bb1eba3d3e7a782cf1ead3d4615582f89e8301f47a8807b029a3d02a90c803115d547e21783669b2716746c952258ace06ec912921ca2d713241a3916b1b4947d631a858d097a147a750c58b1d411da678b8df70ed2)))) (q (q (ReplayFast.packedGroup 6 0xdb663e80f7162d0dae3dc94aa84531fa44c041bf90523b5a045c36d28c500fe045803f021b20740888800811709fc067810d025a383413f80cf021a04b4045410d8bfa0b2c08640519cca0b34702403f8bfa00fca1d82c2807f00fc42b860100a24f1c086c83f01170b3476b405180a2022c0fc8edc8117047405d8051007e08a474e818f006209fc10a805d0d1a14940df810d01160f4c767410d8f523b3c045c50f1db900fe2fe86010ffe17f4300803f05962574080883e807f00fc2cd865700a206ac12088570c0209fc13e8215021a039c082804d06d602d472c94c7097a1a2c0458e03029a38dc1e68e42811712f405a807300a616dc04583bd079a3c8479a8ef307d2053412c815f2422390c34b816d07ce3cba1e6c5ff0bfa18040fc850f1c66292c51389c308264a8c1e6408b80e63b8c784815f04b2053434b8e3707ce022c78043cd8bfe17cc3958a45138228f4319850f0a1a487a1b5c5ff0bfa18046f68df903f2143c7198a271496270c20984bb256a28f2086c03f00a6215c0868dd10b6e02d4a638e270d1601cc0a68e011c0638440af82590d2e1ebc1f38e1b1c7a387a086c5fd12ba0b0c08685b7007e166c32b80510356090403f85d90baa09fc13e82f50a9a20c41b583a9880648421b5c5d90baa153430088270fe23cd478a85391d2108ce05a8e5880a302ec0284227809a041204cc04502090146200803f0b6e215c2ec85d504fa166c04c85290a9e15341f5848b044e0dac0288e5b2472065c3cf8ded0096055470a405182b6014c0198051045208cc7268e6d1cca094c1e681251cc2441402f40518bfa01440cb92210f3e012c08682cb12ba20fa028c0a500b2195c3008241033e52dc0148051021a0402113c22702324882113ce5b044e0464a5b42279cda17fc32b86010482393412983cd1cc20c142be8cd9197a0cac1d44099807e16dc02985ff0bfa09f404c8e3103c238d47348e6d004e062c72682270efa3974296885a844f16dc736825300ee08542048403250a122c730815b0afa0f848f54099880200fc2db827d106a48e4113880901321df44138f0510263cd47488ead1e2a0a6c18183e50dba14e437c48278bfe17f4413885b99c228442b38cd6813316dc01f8401106a089c13e92391012014c10a84130812100c1d9848b02b6216c7828f351bf23c847488033077a0f8404c485b8bfa21ac7848e951bfa3c940f990cb077a216c2ac8a2290d721ac42d81f31cfe376c7388e8704a60c141de940e90d7014c2978e8b1bb639c47438125298e094c882485b8c0217cc51489c5149e28fc50f89ed0c6a4e4a41ac5ff0c0239a47368e491cb614bc0f98a47142228a4204832b143d100601f85b70bfe17642ea860104fa10041a7838f0a9a02540f0920f1cd239b472e8e4904ae07cc8dd40958bfe180400d80948d37095c0f98efa891717fc32b827f0b3630b4908807b1d11100601f859b042a0eec20483d3106a089c7348dd7005a122c34d91d30801215e06b885690b328242348a0c90af17f442c82cb10ae3b5a42cc857021217f48df4857859a042c41fc5fd0596383241dc8e901ee23ca414c2cd1c19209e413852f0a663c62413ce950a5a3a0a400c5fd058636d2200c5fd00be018408e81f9249d00fe01f880108023c1477c837f1dfd1006400803f104e0ddc2ff85fd0c0209fc2cd834f223a10041e98829059620d40869210906b17fc32b86010482202498448319c6a38c412048299da23b741c18db4904f17f416188131da23b3c1c1911d1b69200601f83770bb217542fe827d0b6e20041618ecf2a16431400d8e6a900309f4400812f02320bd2400c03f06ee195c13e859b1e0a542c400801b009e084c120403f807e0e1c412c3891e5100fe412803f1b9520962fe8825058600fc6da4825870a0dec787812f04fa00fc17a810d103b17f41658db4879b0f3493b48138bfa4cd2404c027003a207201fc37704fe01ac01f80431012204c70a88c31dfd204e1bb827f00d600fc404838500d600fc88d880d9bea055470e48099c4620161668f2890030124a8547ff823a0404165811f1c1916ae12985aa8ff31fe4823905f03d63e023fcc7f903e607b47ad47f9a06607e47b347f1997603dc59147eda632501a24cc16d093244f23f4c0f725e51f7e0f681f31ec11f4e3ef87d28fc30b841718b7689db0ba427647df82fa05ec4fd47d391ee060c476445789c6115c05841539ebe1f4c0a98f548fbb048c79d47db85c6505a3eccbc3184e0b7c63f47d5936e26844fe47d39ebe07dc0fc81ed1ec91f462fd8f108f9b2c7c9098c028e2718549e645d3818e0f16021806a840703dc94d90d682a3005c01083c4825f05442e98203025e1f9c3ec939f03561fb43e987d10fa904be09781510ba6080c2b587cd10761c4c31b85f5104a20d43fc9339104e0c8c1a0858d0a42190c3ef47cd825e15ac2e9815104061f343ed858d0fc21fa43ee880108121ffa3f4c8730812221a3eec287273e06ac25086e90dfa04f4a1f887b081222323edc85b11a64e7c40681ab11c61f4609e91da8f9b0544101812f0e26174c31b85f50f9a234c9cf8f6310191f36101812f0e26174c0a886370bea029c05282f70f9a236c9cf81ab1d4a204a3e6c203025e15ac38986370bea1e8c37e874d0a3e1ed42e981510c0a04f43e687d110b2) (ReplayFast.packedGroup 6 0x374c6e883e31f3a032c29f85a905623e521b1c01f00ba02cc8fd41c981be3e342a48f91003e01747d381c9016602c41f583ed07d23e747d18f9f091a0d8a1fec2131f250d8e710889b09ad07267d380df1f1a058c2a48f9100aa01d412c81c90e460c3c8d58535234e042c1fe8f9d103a0d8c7cd837728d61c521fec0df1f1a009400f805d08be3e8c26b8481091a3e7c3be83fd2191072630b85291f4e037c7c681630a923e4402a807501c6038412c80cd004a00640118dd31ba217c427e82131f260644167856d0de6082410a857d1f3e1c8c18785390d5a05040e484811f1e43540db8fa30cce3112391c3e707ca3e8c369c45f1f3915b603a8259019a1b4c8d886ad249605041f283e109023e748758f9e8a9321ac2a4454b8a86152c2f845479ba2374c2a38fa707ca14a403a8fa50706216c43145498046077a12cc56d048a008c0ef856d0a923e9c12c88908a930fbc2b68245003e008c02e80b104263e4c1288f9903c2152444745478a82151a2b6cf9104ae1c8c7d3416b82ce05ac1568f988a6f07bca4a427b87f20174130820b110d095613091fa80bf02ec092805e841f3e8406483ed08be3e7402e8fa5025e0dfc05882551f2a02fc13d820f04d6099c7cc8f911f260bf40ad85332282477437194bc84f73e547d280c91f3a3e9c88e81951f1e07dc29b425587da032402e8fa5025e02c47ce866304c23e44808855102b628420c6c05d048a09344438f9482b707b40f88f8f06623e520a4c1f31f49017602e8f9104f63ce47d2815b1f2a20a40ad8f9504f63ce47cb856d1f4a01747c8809f02de05240968f991f1e019c12a818d003a22940ea456d9f421b2c394875f1f4a09ec79c805d1f22027c88e806b0ada0074452456d84f63ce40ad8f950e521d7c198857f1f4a3e6c7a083850ad91d7e7d2827b1e7201747c8837707260e547ce8f9b0a661e920adcfa504f63ce402e8f9102b607c412480bf0ebe0ddc1c98f9d0a662274a5848a58a5214cc85f8f9c8ebf01747c88fa503e209ec79c809f223a06547cd8f4126be283c1c28fa084f73e9405d827b00ba3e440f9815b0ebe3e74299838329620954456475f8ebe22947cf807904f63e8402e8f9103e605c47d1838b00ca474c70388ad82de3e62452c05d1f2207cc13d815b114a0ddc1c78f9b006622b47d388b70e47092439148b78ebe01747c8805502b644dc03a81691f1922b60f982570005229618c805d1f2207cc05680ab1ba637446dc90dd0a5222947cd803307120184345916322823e4c875842f231122961e5927684f705c47d183e304f63e7244ec3e3113909ee13d889d82e23e8a13dc0ad09960f7c7cf831902d23862089c24d04f5017602e8f3910d6229202ec75f022602ec02981711f4605bc7cc889d02b602ac02e869323a61b9c43581df296e065c7c98f8f03ae21fc7ca83e70b6e3e9a089c0ab014a374c6e8803100663e3c7cd819703c2077c30c82b9022621ea454c38b1f49229604f80ab03be006c0878066913b027c055889d10d6077c00d8827904e019a44ecfa51e7202ac0fc8f8f1f2e0abc895489b8a6a1c923afc1251f411c8e2db8f9487e304bc0588de1048a09a412f8f931f223e540c8872303aa02f436585a70ebe15f41f88f9e8ebb100c331424b825e092c7cc889d0eba3e4a125c24b04b2226a44ec24704a6226e7ca8fa701960fbc33145379f360c0c29b48978726536c85f489386ee0e241ba83111f351c8e09785330a5e3e743918fa682bf057c448c2bb1f3115262a480c91e7115262a48f9d1f4a02cc018838303f2018434980cb0dce3e5413bc247042e09da158c3770166032479c8fa11f4a0494158488f9f2e45c47c7488d8a5e3e92443c0c70161220e0af824b0d2d21fe03b8251235521ee38b8dd890eb14cc7d2439d8192006c1ce48739f263e3c7ca8239042e07dc4d4486b855e3e5a29bc52d1f363d041bd8dcf0a6e15b23bfd12b1f1d1d76a5b869b85563e5a29cc0772291073e06481cf06ee06520e7c0bf1f4a095c1f285390f061d743bf85ad0dc60324a58827b02b60b947cc81cf1f460fb46f0869a8f0707c47d2475d8a720f948d391dd06be004c79b473b9f361c861e593748d373e4c12781910a720754365869b1f49002e05f800a8d371ca41b1837f1f41083e064875d041704bc7d241cf87ce002e0b0852f03e2073c03b800b1f261cec1328215041d073e1248055039e44e40c58191042a082c7c940038a5e000c34d43f187e214bc0f88de11f2606448a0873b22c6085c3458f8f24ee0f2c7cd87970e423ce2001c00300161e0a42dc16b1f2d215e7d0837f1f4920fe7cb8789825a1c5679c86dd87023e820b5c15d02c2057c7c68fa31f32116c2308dd31ba205aca7f8f9082d7117c0b58f931f3a50bc0968f391f420e0408e86dd0e2a3e9a36ec6dd06c600243c446dd87ca14e403b825700aa0d7c39391a7228e1b7414d80bb2356057c1798f98906b05747c648319f4a20a60f68f8f02923e5a413c12d1f2d207629c830307ca0d92409cd9d290920269c48dcd26e111d623a895f272e11e4239897690033ebc76447ffa3fa32623f8cb8f18960b7c5f147b997ba326c16f8c448e571be45c682e917e51be617182e116f117ce5c782e305c22dea292d3832849122e63f8c9308d23292200c03f25410f3623480f7161d)) (q (ReplayFast.packedGroup 6 0x9ac7d38245015e029c0668f9f0afa044c3cb8f9b009e00a41888f9d0706284a0adc05d230e3e7c0b5815b1f3905ae02e83eb02d5056e02e815b1f460fb40b5c20b0161056e7d280e3017e002c79c805d025e02c41f78fa70a5a0934366816b1f2d038e7ca80e31f490506069806081c7002c79c812f028214a407181851f220954718815b1f1e00c41f58f9d0a5a0e0c7d3806107ea1a2c1038f9e830b0504097805d0a5e14cc7d38f9d04c208f20a0c00b1e7205040f981f91f223e3c4359220828305047d3812f00163ce402e819103923e442a881cf242202c47c9826504be45047cc86c722c614d4345818500160be479c41c9832204bc0058f3900ba198c1ed83731f3a0fa41f6824b1f3e3e8c0f692211f1e072410741ed80163ce403c838304b202ec4314191825e01740f68f9104aa09747188f8f02b60644107c00b1e720e0c01883db0f4107b60a08fa7025e002c79c805d04ae073c90880b11f26099412f91411f321b1c8b185350d1607b47ce83e502bd07b60058f391126002c79c818580ca04740c241cf84ae04bc0058f3900ba02bc1ed815b02be064617a8f9c82bf0e0c33b415b801609920a0c12f00ba0502071c00b1e7207cc0fc8f911c623e3a005c0c91f4a057c0058fa7025e017407181411f29038e7c8800b1f4e3e94097805d23f63e940f880e31f3a14cc0058fa704ce09b47c98f9902b645020c6c04300cd057e0058fa71f4a04bc02e826b019247ea071c0c900163e9c13d8f9507f23e94097805d01620914135826704da3e447c98f9903e20644071852903aa056e8ee86e30dc1002e7d2800b0a5214b47ce80e38192225a005cfa5001644747d0815b1f22038c7c781ed28e9038e0058f9d07ca3e9488e8f9b06f60c0c1af8727228e038c0ad8f91019201740e78f9507523e4c418914082b7056c3f280e300163e741f28fa5223a3e6c1bd830306be1ca40648057025e017471a8f9304a606340af86a7017e1d747ca418d9c6a3e4c7d291ad234a3e5411c8f8f03ee085c4d5415b80163e942d1812f019a15440ad8041032e00a4281918282b7168c005855101c64474064805d07ee056c201949c82b73e9488e8f4101c60324097805d0eba21ca071cfa500163e7488e8f9b06f63e841f2830306be1c9429a80c9041e3e8c0b084e909aa199c7cc876f1f2d002e1f58fa5025e033400580e31f2a07c40fb8f911f1e01040cb802906220c6ca5d40e380163e94097805d018e198c7c8839302b5002e7d2812f00ba002c7c880e31f2a031c33140e380163e441ce80e31f460e4c10740e39f4a04bc0c6829f01c63e6214fc3e70cce1b842d6868f0dbd002e7d2812f031a117c7d1816100163e641728f95017e0a7c37042e588be3e8c0058f990cce0f9c7d2812f031a017406392111f26450436585a70b59002e1f38fa5025e01740058f9504be221a14fc0551f4a04bc06686e30dbe47743d781d51f563e7c0c58f8f06320104014425982ce224212ac05d1ded075e05091291f1e1a4c37382551f320abc0f381d71f250956050805d1ea10826018805e800f07bc12480bf019a01748e991dd00ca3cc400341c980b209920c2c0cd00ba046c22f829b1f46199c26b818509020722103d1592935072688a8f8c82270174a4e8f930d261b9c345868f00a604bc058866304d609a47ca8fa71f3202fc0fd83e10f5e044c17285aa829313a417e81888283032c12a400d90ea1ecc006836481c709a434d81de800f07bc29b800703a5033612c80cd004a037c7c680750392081c0718fa704c209b4133826b1f2a3e647c98f91017e0b3c02a81411f3a117c7d18f331f3e3c7c1ef9156828307240718fa704d63e440a082671f26064412c8019014209847ca814910ea07520a4c1ef104e3ce20a0c1c901c63e9c1358f9100aa037c7c6826d1f32099c7c982cf04c23e5405f8207015e01d412c80cd004a1b0c8ee91610dca46aa071c1c901c63e5412d825d1f263e440a086c3041214a48a0883102923ce2104c1410d8607240718f9504ba3e4402a80df1f1a096c7c98191040e01d412c8723249608247ce8f371062099605d8f38841307240718f9504ba3e4406f8f8d04be3e6412d8f93059e117c7d18fa50cce14bc625414181be3e340e480e31f2a097c7cc825b1f260b3c12e8f910322081c0578259019a00948d89161041205042be856c81c7038c07080231ba637441328f91053e3e742a5811703c50a7e1328f91017e0a7c79c82b11f2e037c7c680e101c6096401182af0a8e078a158c1fb1f490a7e0e480a10032209a132c783040e072406f8f8d00ea096414f8fa307ce223402a80bf242e1b9c29c8f9304ca0ac217cc38b1f410a7e3918055017e081c0e480df1f1a01d412c92170dce451c14f82b18dc23e6214fc2651f26064479b86d2840f037c41a41c980ba07247cc811705f1072606f8f8d019a008c0e482070d5a0ac41fd83f5053e3e8a158c2070d5a07241b180df1f1a15247c880e301c2007c0118dd31ba20ac4294853f1f3a3e9418783fd02c609640668025059e14e4372c14107ba15b62408e811f3d0c3e02e81f103e63e544438f38856316cc0e4429f9f3e3c7c16783fc840f009407080e303921a4406f8f8d02c601d412c85491f2201541b1830f003e01741ed80b105623e8c372829f01923e541038f388563) (q (ReplayFast.packedGroup 6 0xdbc30b842708c915162fa91e0898f131c2a245498bee156c27b859121b2537a2a2c67316d1131e2a28413164a131426384bf16862cd45a7846d064a45f4321879b1aba2daa2a3c1332899094e30082528a8b4ae42068b350ce62da426584d9169e2dac2578b01027a0c3c1708b148a730d1c99c4537a6421cda29ac0f7290114b609e8d668a07162c2c98a9289af03dc63f4225810a12f436d822489ab538c11c44518e421e121fec0d70ee50fde1438296874b18541d243f58c120fc62fa922887df06ec1edc5fb09a6148c2eb867b1bce14521d4c7b50dd61bfc909814b287d0e763b28bea86cb00342a74363838e072c2cd925286c31ac4161435f8bda0a3c1468f0721a10cd62c593ee86370cfca7343198ab2181c8e1430fa2221ed437f874f27a20b52181c143028e05b4228400987c20022172c2e5143a0be671582e5064a283a172c7871c550b3e16780f101ee2482167c97b01de2d0215ac3e309d20d743a3847a85630b7c1748c62835302fc17e82cf035105061be8140827301e409c42a789a2171c289429f8b061c0c169427b883e13fc93342778b2216346c2426da39e397a135c0451c5d09a6022808c84cb285c2b38cdc84c7509c2f8424b8376092c14c425988d220ca036c04100d9095e31c934684ab166433a90aa84a719d46e042078bf642e20fcc1f920ca41240f58f8a83f31f7c7b681f9206d07b62e390ae83af075c30285c50b82354c0f68d5b16a628ec2b381bb05261bbc2eb85170a2a081c2c88ccb0812340a125ceb50a2d08260dd8a3a840f0ca41048206847b194432e91d6841f140c1b8854c83db092c302823d0c122f343038d6109fa28ec2ff88b10c0615341b9836f199615ac0f69091041e4ce20f6c6050c0e35841b78ccb06e60dc44588609179a180c23681ed1a56013c107842720ee3b7c2a5424b8c0a181c9cf8d60847b18143038d6109fa4faa0f6c46d03da08262138d2a83db11b40f641d78c0a2d4c2d186071ac216bc6b28209273e4ce402781ab09fa17fc4588609179a171430185c103ae0a4c377862d041e243408b802903822b042c7858303fe30ca107c2a703b645c4a78823c83af181451d86071ac23594104939f2672013c27e85ff116218245e6860303ae187c2b58ccb06de0cd47d88ed927f641dc0ed843310f5075e30286071ac23594104939f267213f42ff88b10c122f343018edf03ae076c107823da81221ea107c28f056a046461994e30286082e83f906f059e40920ebc6050c0e358430181d71f6108263028b531ab6181451d858b0b8a159c0dd90bc840f0c8c19481ed9b7a34aa0ebc6050c0e35841b78ccb0c122f34088898508f242420eac0252309073e07880ef1675072676a95048017002c7e68fc1042e3f2a0c8c24f0a71057e213925a82b712ec07b8fe3089505262ca92b682370cf48b441138b3e0ee2071d1010d6903360ff94e8812f36646fd4061a5264e7a02ec4bb096e34ca006c5ed0bc20af2005c00b20ce0874821400b843e086481e4009860a3792003c19710f5000e00180cb1f42002c79c88a900163ce47ca80091f22001c35b800d1f3a117c7d18fa11f2a002c79c8003016604940b084e903123e5c17e91511f3100367ca80091f2209240058f3903de0034345915922c6215c43a81d500260d82006c00b1e723e540048f9103de000c05980cd00ba003408d811d107e0192006c00b1e723e540048f9103de000c059809d019a374c6e8861b001a3e8c22d8fa10702082403080651f1e00cc0ad819d10f63e6a006c24900163ce40f783e302c2000c059800c8013033402e800910d6046a004c0030142374c6e8811100123e7422e84630a750026088811d1f2a000c05980a100163ce4004868b299a1dfa004c111023a3e5400180b30142002c79c91591f2e1e24895949b1f1e3e7c0fa94cd03ae14a43d2873a8007025c0048f9d01c6044c7c8824900163ce40f780bf00a601741f580031f4a04bc05882671f2601dc0a491ab0a72474c2948797218a3e6a0a4c00300123e741f5805d1f4a04bc058826d1f32117c0b38fa28007044c0048f9d01c63e9c0a48f99012e3e44124800b1e7207bc05f845f1f423e8c0b38fa50716000a0adc0cd00ba047408d82a91f2d05260048f9d07d6025c0058f3901c6044c7c881ef00ba0fc47d2409780123e740058f3901c6044c7c881ef019a01746e98dd1012e046c14d845d08be3e847d183e707be3e9c7cf8fa504160c648c3838b04ce3e4c0ec91630d1614dc3cb802b1f3641dc99490c4812f025c0048f9d00163ce407181131f2202fc08e845f1f423e8c1f38fa71f4a082c1c5821b000e3e6435b8148801300240058f3901c602fc0898f91049207bc43a815f1f4900261ee8f9f00163ce402e91870dba038c0898f910492002c79c81ef017e46ec7d38fa504ce14cc7c991410d96458c394868b06c2002429b411382b6038c0058f3902260ac41318f9304d23e640c881c90dbe1b820e4c077017e002c79c8053110506461358fa704d23e640058f3907ca3e741c781911f49044e0ad82631f2609ac7d380e3017e002c79c8fa503f6044c7c7854504ee15f43718f9f23a61c843cb8f9a8227038c0ad8fa500163ce40fd82691f3203340cb8113294a06467cd81858f2e05aea6086928227065c071800b1e7207ec0ad82631f26) (ReplayFast.packedGroup 6 0x25340bb8138839f073c4ba80f712350c7e3d8831f12211ec607780f115f11dce0bd892489bf197432884f2887710ec07880ef1689025e04b8459893651321d4d4391609025e85680970752116445b931b09be30f44598d3489bf1dcc31c8ca325b5116604b865d0752229c073882708b2324c58c8bfb096e490222cd2d7030630f49fa8bd70c72484c16f90d70dd21bf40a794c487531974217849b08b242b404b84df0f621f840c184cb16b630ec1d4882717a91f866488bf9162e17ec31984b709a243d492b880a8f6318cc856809723ca017426890f50f6222fc5fc47b1812e42b40c191e50c66017426890f51a662d6ca388c3a8f4b43d445f44df8f4a17d4319865d085e126c22c84e109be132c04b9469096e23b23d2c7a5161e2fc414386330cba126c04b87b1117631d23d8cbf1085e1164265880b01ce209c587828717160a5417487b10dd11e962fa86330cba10bc24d84590996397c04b87e103061e943da851f29ba4c949318b3c8fc3243425b865d085e126c22c84cb0fc2439414388cf0f6a1bac0a582948fc3243432e842f0936116426594c3097a304c3b28c0311c61f84906925b1869238e32e842f09361164265890d097a304ca6187651806138426f9469022224fc23c88e322f524362fa86330cba10bc24d845909c2137c265809728d223b628f87b521ce238e2d18862919f43948f8944a918f0b8431987a30cda230e37e85c5287d22fe1b69213162d22964528c3a916f2db46288d49116718e444348b1a9ba2cf2456c4b7182522a625b8c3a914b060c5fc489d85be531244dc4b71a69218e328865b10c5225e4fb81bb18ed224e0c18912912303bc4a6888f830625da446c77f05c2530a3d9c6510cb61eca36fc28703761b7a443c4bb01ee399a439c9ff140a4c0c500477f89764b7a1e7cc0f08d2304a04bc873079e1dfc26f80970cba126c088845f1cbe10541d98721003a019c1cb42058ae60812439c409079f025c088849b079e1dfc26c865110e642b416548759a5a162c69848738202433423a942a90c730b42de47898f122d8a42dcc790b4a31ea414cd0d0d8633da3efc4d71aba0db23b9cc270d86314218fc0f701de24ea04bc3cf063e19743288829012e1dcc3ef8183288e304a3efc65d10b642b4204883f050a215c8ef867b0fbe1e7462893912141215e0c18c20907f060c57e483190ae131a3b9c65d0c822fac5f68af510b603dc856840917f24e1c91640979052197417983cf063e025c41882e90ee6216c8568409107d1dce1748c6516121dcc07b84cb01c7038c909483f85864e1c83e48318cba1904638885b1632135c63f90ad081232949c8922c812f20a432e82f3079e0c7c16f80970ee6132c26c83a9106210248569391291d0ea614583a91c75025e41482df063e060c04b8b2f09b21dfa04bc31f0cba218c8568829079e10bc42d8409107e2d6c8de809690c72d742068b3890530f3c18f882910c621ae0c18ae090c70c7c1e7882910c61394320886b170e03dc856840917264e14916486b863e0f3c0c1882890c7060c5c248298cba1944414865d10b62bac8568bb901ee19045ea922d08124e1242dc4d90ee5215e07b8c22907f04cc32e82e90d7a19f43de86b509961dca418ccf7167230745da80f7050a0a5437486fd291a04cc0c1944d1a1920a6a238bac8fbf0b8c30686510cb61ba437581450e2219ac90c82fe893f060c5e743cf8cba194424f8827079d1ece61687b2879f0b0c414865d0fbe194441882f30eca10bc45383ab288e1dcc07383cf231e38fc395858b098e20fc42b885b26ca11cc7628ec124d5216e9c18d8c90af35e452092251aed20fe62f87db19cd20d604480fc906310bca7d90ee905310bc32e8829101609b40738651288e1dec19986b10fbe0c7c945883117d6060c6094831863e4a244188c6b1067060c6824831a42619ec3ce831f085e162c94193ab25a2345a414c7df0cba4d04217826d0ebe52fc1d3449f8e16127a413c80b0222035c33b47df8cba4cec19d8827266e1f7a413c65d26760d1c19d842f101619dc13693ab20f120760c1896e8fbf10bca3487838eba229a2e3c5c7191e05ec4c5431f8f060eec32e849b1cbe0c7c39090d08f735244872469d848e1a723d9c4d50b791d163a282968f5f163426347ab85c237ea3d2cafd161e43945ae47a1a396322a3c4d2c51a791cae39587b88f071dfc26c87828f0f1b0c69c47838b22163497d477f8cba1dce24d8c2e8edf178c2ee85e90bde46223afc30308a91d7607c80fb00511d1e26284f28e7712cc98743678c020d9a1d7c3af0f55088e2c782228c1f159c30747298976305a393c1ef1c11083e30b820e8e4b04a48fb4723816a531a38ac02d29c91c0e30b890c8de7109ca7645df8bca177ca7c46ef9dce18eca3b46e58c0245d2371c59b28a11b7e2c590bc87f719c46f8422187f6088236ec5fb2731021e2c880868db717d460046d38bf24a02366c63b1e391b1e14693548d8712ec95a46b78aca49b2356c1c703960664a7946a78bea17ec5a8469b871e1d0a347c04b221119de07e8101009a4cea333c04906260f3c1a9466384ce28d2316c31122d9171e0be818312a916b619180e7075916ae25a832b08d222ca263cb15098e2d622d3c4b709a1160e85682c28adb03ec1a183ac881f12c409e840e8a97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d40a041ad8cba19440888117031e365c279803b01c6025c0d68111022e063c6cb82c4890f044408b818f1b2e194432e84f3099600ec071809705c211f4167860b22061ed437f874f045e073c25893d1287d11f601d80e30222197409180e90ca2103420984f30996126c04b821500de044408b818f00060b846cb847d091e0ab43f7447da3ca08a48cc839d1fca231c7a18387078208ca114c2e1024a3d241568f46824703a432e8651081a104c0888117031e365c08c84f308b6136c265849b0076186c0718097026e543c856847d05520adc11482e1203a3ffc7bd8123073908a611481ac88fb4e6c1a786570c9617c43c0851d002e1eca1cec22f027a246c3dc898284531f741144325827a34a407b8b5085ef34ac07b8b52820b005c00f80a7020a0bdc71c4317864a107a0d6c4cb02f626144c081ad12490b163f4822901de2d1a117c13d039d00ee339803a831f040437980fc8077044401d413b8192104c0ca40ed95f211b457b403d804a0074082403b8596197432891d7022203b408880e9012e44f40718101063e3f8401e8f4700a601d418f810102fe05ec0a6893b128a24f4001846d0276525c1178237046a543c8018ff51fde3fec8008305031e00ec0fa8ddc807b040404b913d063e3f848ec803d029a000a071c64b01c60b1418b84870ca2195c32e80970ce6365c07386f309ca11f41ce82950dd219ec37e879d0ae215e414a867b0f3a1ba43a6921d191204f427984cb0926170c8a6457197f648745fc448785060a141438486873b0c5c16280e30c9615c41ce8283050a121e7238b6e873b025c07186730ae22fe42728d9701ce0b1423e936d052a435c3748145090e2fcc2b28591073a2fa22b8c09701c6365c073864b0cae19cc16283170de6484c37486fd0ae215e66438ca5027a52149c18575a806044407e457181c6365c07382c524261ba40a2848708261296252849089af316c256c58b18bd12962b3856b18b512469a289fc890f04bc18b86510c96195c32e80e30ce644ec6cb86f30cb61d4c99b8485067600a43ae8231090e01b4a0182cb06ce13cc0f184cb0fda21ca18bc2c501c619cc6cb8491062d11f625284ad08fa12c425e8c670eca057c62b8565190512b62588bee88fb0a1c258847c894b12c4643449181ce04bc411885f221e219218bc31701c511f664381d722990b1604b8b0d15ea04f425886510c96195c0718673162e1ff458c8d970de60c5c23e80fd01b2500c16282f30dda2b8223ec47d16310c5e89d8d970de60c5c06b8413188e3c9a23ec74709960c3c174811115c1103e32b864b273e13f419d93f70d1d038e07184de864b311c0e1841083734cdc9da40e381d2025c26580e30372253c63984710ce6321a0dcd36d03722fb4585894d027a0a1c25880ef0ce631f423c829521ae315437486f1080e1d343178c65092a0efc0ac41b9837224dc238867317f106e620e84ad027a124c3a890f50ce622fc23894711225038e074865101c61c4c0dc8c7f194a11b42098c62837303a407186510e26025c0dc8c8718e611b42098c56837312c40dc865101c61c4c8f2809726da132c19285d1083a31f4585813d081e125423e851f157a1ed4873857d18f511f632880e30e2631f40dc84cb08460b6433e87bd21ce15c463d44238aee31ea207cb0b0ca2038c3898c7d0372479404b936d09961d54322867d0f76148454190e70ae631ea192c1b90ca2038c38991e5012e4db4265832518fa2c2c3028287027a103c24987510eaa1aac33e8a830aea31ea192c1b90ca2038c38991e501d2025c9b684cb0826103409e840f09261d443aa87410cca108c236836d18de0c942244423960e314c07b8729078211220dcc65101c61c4c47180e881c7047404b936d099603a426b88b70586038c5b78af517de546c5f688810c1a17ec142841d0dd205143a684cf092219a42bc8bf681c713940718ae117122e1c07b81ad896204f420e93d72425038e30e82e901c631cc4248b0b108e27dc23e84b1027a1d2445986bf084610840dc81ad0949038e17488ed161a03dc07148ed897604f420e88b2916f132c32884d709ba0bcc89e90cd116e238e5fc8bed08da104c5f448b7916e321c6398b89161a0ba407b912e916f12c409e901d27fa0ba420e8ae1092603dc6cd875089af2e545fd8b19191231fc26b841d095a04f424991e30ea122ce87d94c491032dbc413d48915e91f8609e84b1061d1f1658180f718491ec656f80f716e51b5658280f7184d04e657980f7178503a60748111012e08f489e8139204619441b041a980ea12341ef813e827305340d48fd501d204e40d487b10262042c04c41a981d2053436a814b022204ac1798003201208bc11b82351fee3fc47fe81f503511b56074814b0da91ec6060840722351b56095812d1e9905d68788226827319743288d970e8e44ec8c7950f0e16391209ac0b51d2503a607480ed8de643a46cb40e9812e085408084df09ba136c89e845f01d23fac806807500ae2204a4b822f046e08d4a87815d201e3fdc7f88ffd20160f741848247031e00ec05f81350da903a689e831f039e04f48148057063e073c09e87c5227a04044409497045e08dc11a80c501620914815901b202e404c05f8039031e03b40ba80e9027103b602b87b1122624640bb80ed02711ec602b80f701d6) (ReplayFast.packedGroup 6 0x1d742c8927f25562fd43638b6e83031f6c60641418076050457e818315e9050601d80972696187407185f50c7206045a4813d035a2cf420e81410d5e1cf43d181591d3611248de83c108122cba0a0c097007605040c08b0f169204f437e889d031d06b601d809703022d2409e8b0f0282197432b864b114e03e407d81ad039e1bdc3888793040215d4575828b24362702100c807188e462c5aa928316ad073e37f94c5031d06b616f818f82222baa0c0c097030205040c78183035a044457082e9163106b63f08b18831f060c2668b18828300ec0a088931239050601d80f182fa05ec58740eb82822c8c2b589c481c706b404b80e301d603c40e740eb807603ac0d680e304022c2c0c3891881e300ec07581ad01c608040c7861d22ee03c4489822f0ee5080659e80f11239038e08880e28303060c58640e3807603ac071886b15d505e62fa85651ad903ae073865d114e0b1401d8097047a54540c782870c72038c30e85f501ee31d4639884b170e04f40759387046e27dc63c85610c0e188c3c986ff0e9e52a407ac2d908460c3c24a40eb847a03dc63d818f047a00ec04b951501ee31d463980f501d60c940c084210b86038c10a8861027a03ac07a884710920a1c31c85f5290a0b641288201061e129c24a86d10e12191485982050f76439c0bc82ec830310842e1813d108e21241438c7b07462184a4282d90402129c0bc818110fd0c9611e80f7031e025c639813d007631d4a8a83250f2618743ef43258e9e124c187c4cd18fd0b1607b81ad05890bde0778948858b08f40c78c7713ee183c63f42a38c0e1584311423d847a03dc32e80e7114e00ec0888890847b03dc01d865d01ce229c0718183177108de32b864b0cb64cdc78984fd280908be26687aa831f039c32e88a70cba063c01d883f01ee19740c7803b10ad038e117865d01c6063c01d80f7107d08be32e80e3031e039c01d88a710ad063e0738af501ee229c5f640e38076025c0c7829b01ce187432e80e3114e0f3463a8c7309164ff411b40e3812e063c07180f7161a04f41174237899a1f82117c6090c4a1e4c37f86bd1631038e32e80e2835b19749b040e381ce0a6c07182e9114e1f620c7c2df046e048e16f810585161824074c6f70545038e85082370f2500ee04b80e30ce6041407482df0076063c0d6818f01ce365c11782df0516048c07b86f70e221e4c90d8a2e845f0b7c32e8651047a2d4c1178b46847b0b7c0d6c1ad046f1bfc0a594c4831f039c6cb82df0ca219740c78b51168a08bea2d88ec831f063c07b8d48831f0b7c27984cb1c761ed437f8325298900ee08280e301d20b7c14586510cba19cc04b803b031e0a5437486f50dfa53146d4852c831f2db45a8813d0d7a19f43de945b1c7500ee08280e301d2025c328865d01da063c209803a835b197432887b50359063e30482df0c461e4c3c884f30dfe051426594c521ca04f45a9403b825e038c08280e901da0b7c01d82f30ce6195c3258141031e159c2b582c316422c8c7ff93372672185c27e804d052253f20c7c0e3020a03a4076860905be194432e818f139206b6a2d90e4831f0a2c3db86a5054505062b094008273543c26a40ed85be394a074c105012e194432e936d0ce6038c32d8139045e182407484f309ba136c0768c33160a210414284b1229a435c0a08c0d0abe063c62541418ea61d946228591183903b627982e3099644443db86a5214e09c489f812f09ba36a420985bd109a2bdc2d88afe81d3194432e945b0cb6025c07186510cba04143398139045e479407680e909b613ca076d51b0c124db46198b05184e0a14757841d229a22ec37486f1099e142c32184f5188a48cc22440e98ca2197407480e30ce600ec0828139045e196c04b91e5028208f489f81ad01d908be6288b031d5e1ba4279814527cd06b62d1812f10c50506304951b26da0b8c1d487d918660a1420e8eaf229a22ec37486f1099e190c27a850b089248cc39540ed81da493209cc0e301d219cc08280e71b2e1b54171860d0f8a04e433580ed8f6e1a942098da901d904e6328865b0b46137c26592ad214d0416339803b01c6025c082813901ce365c3d841398ca2197427980e30076025c339810515be2dfc5ba84b10cba2e049b6865b0996137426d81390282439c2d1881510c505062fd87b50f6e1bac39f851f0f2a0a5414c921d0ba206ac28686f90822444c1918b7b0892157c5b9875316e104e656f88150cb61b5c89f91110f6a1bac14c81ab0a1a2de420893372a1e1eca082c6510cba04e417084df099606b40a087b9179612c409e81052895050617081ad01ce365c0a041ad95d21f84578414181ee2f040a588ce827318e45e68af3027212c409e82872426435c374874d0dfa2a0c27984cb092a15dc5f2413981ce365c09c412385161bac37f8295298a039c09e8d9705ed0416382867d0c8a1ef493284928077048c117803b01c606b41708417080a04640828141016104160528104846b07742d893ea845f06b420b840d0de6365c71780e708f908a61a9811103a9063e42681418b62218a091c4170222045c0c78d970ca2197407484f308be132c24d803b01c6025c209840d024606b42439497046e08d43988e2f005619cc0a0843b045e0b84467812123320c3c48d414184520e747f28fe71e863f7c7f48fd902fe)) (q (ReplayFast.packedGroup 6 0x1d121e0c07700e601e47e3439d898a0ed21cdd3bb2069042688e819707360e740cb8041234a078408481cb014e311ca5d43bf8eba0eb21d4c63b0be20e8e21b843500510e7602081cb09fa52ea1cdc04100ce0284894911d032e0e6c2a094ba87370e74a5a804100ce02841cd9128873b010403380a1225244740cb854329750e6e0cb919703950c967eb8155200d0c5e1eb87a8861f011c0e540bd8bf612ec07b915c8003092405e8001217502de27b81bb016d0bb6300876a85cf4284851924c858b11b42348a9a84f718cc4684251936227240db81bb14e108f625e8cac846f18cc2a441e7897633d20c7c077048e46aa0b3c9d513ba11a44e941478b3e0c5c99b8f0681cb03948c7849908a505060a08d130b2a2b3a0a0c5930b222ac2076d3db159e163c6c140e38356128205bc55d0a2d025e92d85eb1b4900ee01d8083012e42b4071818f028e30ec32e80ed0282039c05b41419aa204f40a08bd502f604444c640ed9aa204f4a3886e90dfa03b20a3c18301c7020c01d865101c61ac464840e381c6025c32880830d62321a071c0830736059c63e865d046e08f41a3833b069a038c5fc813d193a217c04b8a0302fa255c08888a717260b0c3ae80f903a207040a3901503ce46b47178238847b020c1cd816718fa19743bd423781060e6c64c82370b16328211bc0830736059c63e863701c6020c64e84f7084e063c5fc82870076025ca8a85fb0cba1344954933282cf19443588439010600ec04b8bf9027a059c9ce87a50ea108c616f870f29c1081644e8e7729c1063e856818e840717dc6b6418f8106063a071c0830736038c0c7cb1700764b020acc6ff0e9e0b542e886b281c700ec041809707364d3432d85fb01c62fe46438c910c7204f40ac836d18fa10740b3939d0ea2191487a874107ee11240d591130a42144464c4167a7f232920acc0830736038c5fc8097190e04f401d8c91269a196c652816702b232820b3cbf90c7217ec55e85210f4619149e98d910afa32820acc58b0b1a326463784fd28bd050675790ff1139038e071803b0106025c1cd8141030630ea0a0d2130dd21bf4076813d03063542076d44b030635ea071c03b01060e6c32e80e701ee060c05bc8a71a65020e04b80b7010605040c780e301da11cc7638377050e157c2b589ff13f204f4328865b0922444c0d58231140a0a5c2de86e90b464f4a076c0b70106063c0a080e3007603b42b589fa81eb18248a640eda21e324a05bc141031e0a1c31c80e30076025c90986e90e9a1bf40c180b7221e45342e181d7096204f486b8a83092e15dc6bc40b7812e038c0a0818f0106060c90986e90dfa46e43758711028a085401d856b016e187c52287b928960b8490a866b02c205fc09e875b048e0f9c4509138816f025c0718141031e060c90986e90dfa1d34143863900763b042e181d7096204f486b8a83092e15dc1024083816e060c04140b7810605040c782870c72038c01d80972a2a02dc86b92a309ae03b463b858b18f503b60a080e3031e00ec04b9515050e18e486b876502b203b407a817d0222254a0acd2130de218bc374874d050e18e486b86091d8a03d46418c6b027a056427483bf092903d62c8858b18d903b65c68591170902de01d80972a2a020c0a0818f050e038c32e86570c96484c37486fd016e1d4c4218c57027a05f416a8949114e03e407d8c470aea0ac45c140b7a546484c37486fd0e9a0a1c31c90d718e604f407a40838282063c14380e30076025c32e82150406020ca8a8c591902213c3a9813d18ea10740768b8b24261ba4378874d0dfa18bc321881f09260b540ac844907be059c17380b70f1903b601d818f10a605040718237191a181c143914d0ac227ea041c203007605040c780e3012e484c33d879d010604f466188a301da2f1411b8d4d054628c2041c0830282038c0c792130dd21bf4143889d040600ec04b8cc31146075c5e2914d046e4c1c6a640838282038c0c792130dd21bf4143944b0de218bc3a682030c7200ec32e84b121ae05640418cd50ea608f41df881f1a6908f60a080e3031e484c37486fd289600ec04b865d0ea620a432e865b067e09ea101c141031e038c01d80970406322c6a5813d24261ba437e944b1add080e0a080e30c3a00ec10186410b2208f462c8c690eca31d44fd922d244a122a11ec14101c6063c90986e90dfa080c2c5803b012e081409e8d4e840b512c6bc42038282063c143863901c600ec04b82032482453425881d68407159c86b8d21040612c466142038eca4f520c7c14101c617d401d80970cba192c32d9519031e20b461486370406109c10292ab21ae13441178b77050643d445383ab05320c8c02681ab047a300c3b28753182630d493f8c37022e1b9211ec55f0aca30dc8898c34840b00ec0c78205186a162c61c42058406109c01d818f24b60814609422f8bea44ca101c03b01c605040c780972a3230849169415185218dc32d8203081208141e742038bea147c268879321ea1d0414c820325a606ac1918411186908162c68c38831f060c0c78097007654640a080e325462fb20c7c097007654640a080e30cba195c325818317de18dc0c7820522622dba102c65d084e0444100c8a70756073e02681ad822e03f20c7c823084e11dc23988a7075624dc5f483230eca1d4c1998beb17e6) (q (ReplayFast.packedGroup 6 0x22ea2082bc80df01bc201806f06e6022c037812f06de15442d884e12a0d0d9632d9440811701bc1b78365246e022a1b2c36500de0dce0ee8372884300ec1204373825e0464a83436580de0dbc91b938c869328142b38c9a861f26dc2b38b1085cb1324215909f0eba0d241da417382e6178c66c42bd84760c3c11f42658aca27aa037c06f02221ca4132406f822201bc10782650de63c9c89d406f822201bc132c4a50fa6159c2b585c91999098e132856b0aca29320edd2eb098d01be206806f02220d3c30e82cb210a0b942b3856b12c232b465c8701164105ce2f1858d195901be30e806f0452098c0ed85b10222180415c82cb02e50ae62a0811905721b348fc417382e60af20edc36503b6083c213812f022e00a4a7584c121810d9622f855084c701bc11484270c02186430e812f0222046423282cb022e0dcc1b8826306ca16c405880cb01924c643e942638c320ae415d854304c50d961b98427025e4fac8c58365016253ac32c864f0e0a09fc264842086cb02841b287050a5a1d0a114c61d0e2654342b3885880df10340378d970de608a489d472f955e147a037c1110e5201ba15ec619057a117c7ac47298b6216bc387c12f082e1c3a389c56b0aca11b4513406f8c3a0b2c03781dd025e105c202870f823202c2037c20f025e4fac2a88965001a0dcc08c8ed3081a0d3c20b806f016237841b2931905ca41ac841857d21111c1632c864f0b791c0625c92fc8ddb17ac22e938c8daf1a3c1d344e189ba138411046c192fa47d44b54537885214da35ec4bd24f508962ca822486cb186412f826106c91abe2508dcd242914de300863b0a6d1a9625a84b319dd1a2631991188cdb18cc31a8d848ae334dc3618b5e8a9312f45cb44ad896e2c7a218c43127c10a8625d84bd194d095e0d593ce82b30ba4a3684cd027a05643da415781ca31840ab817f8306334a0abc0e518162e941458cdb0bee33a433a8b2702fe055c2c58ce482ff15d465f88bb0b2210346594157898a2e94174860d0aea1bb409181571991048ea2d866c820b0c8c89d40e9897612dc65b40e58302048c0bf825701ca1cbc145810518b6316425b84ad01d104163048183020a132c3f0910319861ed440586eb01ce1f32082c18305421af437f8104854304cc09e9191198503960bf8609030217d433a84c50a92039415084cb0fc2511c62b42a1898a4ae2072c28b098a19d4304857501ca13cc265913f220615642b387b50f6e1bfc35294e9298a0a840a786d70cc2162c36040e5898a19d4279840d099603943f085711989152626286750aea3014279840d09962ff48818591097a1a2212bccdd18c615243048575081a32d42c884bd0e520fc20bfc181174e2e7c5c1817f03062e720bfc6050bea19d4262840d09e62e5c2658591097a19b2091c18104ae1c3c3898123282a4e1ca868183196e12ec0bf858b19a105fe2fa8e7d0209048e0c087050516048c0bf8c55097603a42c8840d18a503a62fa857501d105fe2ba840d02fe329c2c884bd0dad05fe206817f02ee0a2c304857509761b5c2c8859310d2219c35786bd0e0219f437f87950d4a1ef4388921b28fe493487282ff04920f9c89c46af826604f4a268ca88247316c35786bd0dfe048a357c133289a1aba382c575180a2ffc5f484bb0e0a1b5e33a85f50a3e42e436b87b504e2132c92684f30b4619642de47138e1e095c2fa8575181a33746608c63272212ec389889d0cfa148c2c58ce68e2704cc09e944d19951c3e12b8ba7173e2e64a0e84bb081a2e5c2c885450ace273a12bc1810e26095c387872f051639ba397cbe90306300a387c54918c5095e389818104ae35743c9870f0aea30145ff94dd0e0b164438242578c12303466e8cc10976095c2c8840d19691c4e5d38b9f16e22e0c5cc86050976095c0c185910e262e72394c567142d1c4e2068b968e1f0a2c7394705881a2ff20abcba50d6a1ba41458157052a2c9a35ac2e9028a1bf435a84cb0e0a5312384c4cd218d1c1609991908ddb04f425886ec8df303dc8a6419185d20a2c30282e721421e4c3c8879d1b92058437f86f50cfe0f9ca7482a1242a02fc0c846ed8f461bf435e42b1973211c449340e98c1a147c074418183022e0c0c082b117d106060c082df0fb62e9a372c4c125551b562ba8b2326ae2a7a18cc28506311b4e25b83f08da30c8c359c0e71b591abe09e8cc48d0b158466b467789f21cba332c32301ce0ed2322d0790ced18be25884bd1951187e25b8b9c8c1f12f425b8caa8bdf0a441a945a9833a483a29fc53f0b5102de75a80b68bc716442c58cb08b93061c4b0447d89720cac23e85c10b861d9c8c045ab8b26162c5504579898e49f467245778ace156450842d189f20e8420e832b0972392c6b68771238e187c16845758c6618d467345718852532a2a4c18319a914b61a483aa8a1b18dc85a450b855652da26fc33726a5135e0ed93e4899f16fc2e48684894f07a46d5449981de453224ac4bd07e1124e2608894892316341f8448b8c6e51ca07ac28501e9121e2d0824288fb16442d54437886e11f46bf856919c111f62b1855d19b510de50a8a4b0ab6294221ac5ed0bc617a42f78553278a4bc2211c6d3052a172c2e89226884316f43b692bc87ef18049fb844d0d1d0f7e828917e87af05547eb43cf8c92229a1e6c53501ee) (ReplayFast.packedGroup 6 0x1bac1498579960e060c58f42e7800e0b9c2bc41dfa66e4e7c99c804f0b2e19d420681df0e0515e64ef90e313910b9e25d86051aba04243c985d10dd60a4c4db81831381069e0d38229273e06ac00382e718aa33045cc870d16390b9e1738229273e069c27e856b08e64484512840d0ec50f365a390e317850b9e114939f034e4ce402784fd0356001c0e2819727d6168c162856b18aa33041738b98858b26f487189d2834f0f3433a800704520bcc9cf81ab26720c8c30e82c3034e0604162907c834f001c2b5846d034e1f6c4ed89cd133e272ca0d89b2879b08a4003884f0302187416d82f3189e4e7c0d59339009e0c8c27e85ff0bea44840e282c30ec6065c766825527d60d6407482c50b46130c2bc87b10799213e11480070ad611b49cf9339009e0c8c27e81c5032e1f6c9f585a31fba4f02421cb9925962c72162c5750c3a46f4162923d01d2210ca0a47038e060d42421c58f1de9077e910936f03bd1ec63d8858f21c629c45348a6702b229723d8c5f50f62210c9b4886d14cd1ec69b4886d15f50f361e6858f0f610f361e68a728f631ec442183cd94b60a1c1e6484383fe392c2e68c068f631ec446041a7a1c6131c4ce89c9136a069c4e04815902a08ea389c007139d08a6131884310a618cc00388570e2608a465c884f1641215e5cf846d1775214e31980070aca159c11489b9139e2824427c173050a22ea421c843094a35743c9879d0dd619fc42382e3109a15ac59092cb03ee0bfa426cd5d0f221bd46d489c2908f001c4eb856b173d210e31980070aca159c4dc89cf1412284c142858b117508a620682289083462c2a745419c6a150241fc4bb096e2cf2037c33b00dd20b631986351b1120a625e8a188fc3009c3f041b98b3e06e240fc51d07351f86012801d2242167c40f454183c2097411d406f89fa0d342a04007800e104c03747db939228bc0ad89f280df001c167806e8f731d748cd466980320d3433487de8e1f12c425e8cfc8e0f281c2b08cae8daf337c2c78a9e8cd34c042ff812f083e17ac2f285e10dad0b3e6cb86f3057304440d6420f8c6a147c8fa858f155901be003820f00de103415c85970cea105c20282cf0b7a04e49598279010608fa09cd33702721042167c007080a04bc107811918590ae6387806e854317d42b5855f13563c4450f420f80de001c38782b90b2e1034334939b041e00740e28c5c841f187403780070e1e10343b192850f0a0a8415c86690a3a17b42cb867527361ee41918119082e04bc20280b10c6604443ec87db0bea1c1c0a987e10abe11e4167820e8cd3046420b812f080a02c420686050c6601bc38781110cea165c30e85f5083e17b427f8501250a1df43dc87850e0e16f42d182a1246e132c8bd866912ca4fc498a87b485430a8425d855f1a491c1e12f82cb0e0d1c3e27e82350c361b34387420f8bea083c3c986251aba17143038ab321ae2d9a40fc12f1e0e311c20f444b9aea1584522420f8e7e147c2258aa6800f083c03785970222001c40f8dae8f730784a06935a800f001c08881c90c3a1ee21c8c597025e1044a2a8f06839307242b08829072211dc479482988d24f7a222c3410fd10e46697856114490d7e6a18561145d04266c78444800f0444037820f0b2e3c4c30c939f021204bc1af861d059600440034109872204247d84823955211a455347dd82f6060c4c447bb999e32ec95a8b228ec7165c86887630909083e30e943b00de165c3dd820f02221f643ed8823103e1f72411c47708f250c240fc0d701fa012c3ef47ef88e60c323ddc20f28661eec676881f0fde208c2b08183199d208e4dc94af1411207e2b5855f061a271495a8a28902b4acc11f47efa89e27d212dd0771c8d0836106825b014250423f4d301025e107c2f58501077d1f863198a071422284c3d58a0a8fbf04bc2088485069a311a3eecf7f023e40123edc06d28d610423ecc7d90ac215ac4b147d991de157c47d47cd868e236492d47bb8222083c3dd47c5867243423ddc61d00de057c23a87b985961ede0809005059e15843e947b3825e4c041a390ed083e1bb6280875c834309740d0430d8ad6157c51f42b9a86e4a42107c61d00de4ce49cf804f09fa18642cb85ff025e1b3415c820f2602109c9fd94f1224a106215cc61909fa1b3499c939f009e04bc1a3833920ee044423a800729e20c348928dfe800f13f430c85ff025e3a3ca0180070dd9083e30c85ff06a20c54381820f06e20ae423247ab8b1a0e8496447a59aaa35f23c6c4bf0cbd01be3c6806f082615da3aac58d268d1c062fa87010eaa1e942b08c952a0230fa3d2c9eb2a0227f23c6c06f0ee71d54342876b0ac24d0a3b5c18313f91d563aa84428e7b11a439e94b28ecf15642b3844308d228a23adcc950ac227f23aac5590ace060c4ff47518ab2159c2c88a1e8e9b12f4677473d8ac2289a35bc6b70e791a163428a3c8e9329ac55b86c315851d1666e855f1b010fce8c883f304d91cf652685611b011ca6687856114391c0699585590ace12f450f46b78ab2159c52946858ac235a22bbc6b70aee1adc3428a0e84cb09944f1426d8852130413646cd8b5e48ba32dc58b1359178e30085f10c92114a175c6010c7610a42f8409b81360baa2e4c13d0ee1150ea7580288a83180484f93fa8a5b100ca8344e184e20af21b9c2771a29)))) (q (q (ReplayFast.packedGroup 6 0x69c2b38a6b159a2a448fa82850dee1c443c9921b05c62b420d3c0070212182400a89a9133a26b485882850c6a106c45d90d7134a03bc47392ab0c9206c20c8c409002904260038a7b0ace267a068c61d000e0b0c0e385f501a2024409181090ace0644263830f0c6a09cc3f182e316c506469b581b50cf6395c2914109800e187416180d1002a0244091810913862924142863521ae22ec0778a27045223e2084c0070c3a0b0c06880150212024409181c70bea064426389bb0c6a4c1404286311f72143c1e38399074226fc0d389bd041a08f20d3c4690f0a0f7a0c8d357037a395a091c1c7000e06442b394d302462eba0c8c9b313ae27440de8123810a3ee2084c1c70db619ec0918609268e18d472b84c7037a4f22068c0150bea042426890f5032210343b280d1034e159c9b59206834f069c9ab828521ae03dc51341a78bea0c3c4e481df1381034606881a701d5064600391c5268e18240c889de847b17d428f93570f2623a485b8413138108a614280070bea134487a829501ce0f3c0d8420d800e26ec04281b10c921c2c6f441b18c0204bc213836f0ada10d408593e0834f18d400381a70ace534c05e8aec834f26cc9ec89d68247071c003809102460646003856729a61b7457641239366275c4e881bd010a3efa084c6330c6a494433640eb800e4b745dd40d1800e2f642b389da819b16542c68ad2802b033407582290aea048c06680150b360d9c0c881090e0e12f40d8858d034e131406841a782120a143049431034e51bc3ec41b1819a284c2b08cde834f4c0499b812f0fd20d3408580288323166c3d9840d0fb20424a188609290d005611e8015097a08a40668706802b08f40c88123002a1314150822904c615d4068c5f509a24aac87a85eb26fa4b2a00ac229034e15845098229047a183c150828504c6048c0c885972602069c3038575087217d428f84d121ae3b8437b90f501ce034420d93632596202c22983ad035600e41db864f06463bf496387df0a0208341e0830d002a03bc0858906802b15d42fa85210c6206c400a93b30b090c36077810b12b50a8611481a70ac21c4a11ec39f0323069c2ac82290aea048c06680070bea064466c8b9f0e8a0a14150823d195a3b843d5841b0dca3312150c40d24bd069e11485750246033400385f51742337c54f86d7050a069c2cb82a1195e12f486b80e701de202c4b18cc70fd20e8419181488543001c06681230452337c1cf81a7953e2e842ba8cd7034e12a433b4229819a03ac2af856b02460334003812f0452166c15084c506ce4cdc980840d0cd2427c52789d9143e1ee431a86090b1a12f43ec8479268d0a86066857705421fbc2af856b000e0c3452789d9143e12dc31a86090ea90a862cd87cc845303341bf840d04520e142af856b149e18d41504229819a0dfc114840d0c12157c2b580cd149e26ac50f86350b1e1af21bfc0cd045218241bf420f8bea18941078792873f057c091437f8abe15ac1868a4f135618d477242298abe15ac00389d8824703341148123272908a606680ea824708a42ba80cd02460dfc2b0810914260a1420688bb0b1a281a1bfc229024615d406680071742337c142840d117616346574123845203340914367819a15da114c0cd01d603349ca80cd000e15ac2af846d229627620d3cba10daa335a00ac3a1073e0052091c0eb272a03a495a93c30f75042600389cf0ac22e82072c58d16350336066822901c90336091810901ca14e49cf81ab26720c8c0038367034e098c30780cc86cf001c2ba85f514ea3c445cb426584da202a131c263152e163455042638b1e165465840cd8aea17d43d185230dfa19ec96584c714c22ca40668af681cb001c091861d01c9077e3d1814509d238ea0c8c5ab153a163c66c41238212001c0ef81a70212048c0ef85290aca001c39582f30b3615ac423826304ca12940c8837f0dde020c12941df8246077c114c007266e042427e91e9025e166c9808029213e0bcc99c84fd0c02185c36694f101c217c20efc5650ad6211c2528a3d04c611cc42641a7a672165c980939f025e13f430b8d970d9a0fdc17994f0833712f42588baa8247048c08480072672165c27e939f0c2e1b349bb82f3001e066c1b341238212069c0ef85650cda19d42fa840d155e08a41c2812314d63c4459841238aca17d40918ad11e223452091c2850c1215942fa8123097a3c340aa90d68247131463582e30e8e136409182c5896233ea114caaf0c1219b42629347058a4c8a0efc565000e2f7420680070aca29ec5ec858f0bea2ebc25e91c5070a077a0d3c565000e19b41148609220e0f34557932b268e0e1423981a71a090f3608484c9000e1594114866d079a11cc5aa8d6b1ade109c45382850b1e4aac07384b1052a352c37486b518690f360038565045204249038609058b4d849a442298cda29ec5ec8bcf25ca2f720efca7b17b22ebc31a8f10834f17d478841098452001c9cf81ab034e042416281df18aa33045cc8b1d1412210c14287032625077e003856b08e6077c51242c5800e0f341628d5d0ad61e4c3758842821308a40d3939f0356001c084846d08d2077c003861d270a4e1c9c891bd141a0a1498992cb0e0707c4173c6e90dea43ca084c0070452069c9cf81ab26720c8c0ef800705ce15ac07494190c0a357408487930ba2) (ReplayFast.packedGroup 6 0x189c3ca86350bea169c8e081df0d061b544ea468389f2162c0dd8d9483d31824965868303d24e2a372d36b13ed1b763c98761020a3c5a36dc61d05921b5e000909084ff166c050827f0ede08ea36ac4b723811b3631a91c08d7b26843ea81b714bd111689d83231e2e114422246bb8b1e163454446b7961e4b3454746b5a3ea2cc2342d3250a3d19de2c7858d14ed19a699d892c8b4f169c575465d8b1e544231fd445150d189675884c68aef261c3d045058bf647d223ec46908f910de2bb843683db16fc0f644d78be6364a261c50509ad0ebe26183ae8be713fc3e244b38c6a301a153c5f7054d052625e814884b312cc12c42f987760be20f6c63d03d916c605f88828ae318e477a40878972021a2b3c4b11659133e2cd825281130074044804d24cd0fce00091c1099e349a1d9c26d076602b408383f28acb11b423c89808aa312dc69844d58962545a225c4bb09622eda222c4b1178d110e5dd84b3179d10f6a6e8bba885b12dc25e8d08876b0dbc30b842707fa36b21cfc4c50abd0e4607593a527410b1625e82c486bf03dc70788ba8693270423489bc81a30344234847712550d0e2588cea84f32bac2348ae6848f12ec9734239897612f4595422b89764aba0efc4b7179d067e5e78bbb256a2bb20c5cd390d8635aa084c36f266e13f49d380ea8123035c0984083867a13242d086fb02362354215842d106a499a00ac4bd12e1000600a84030812104c0008091025e020c1388c2d031604540a34083802a001c30e82c3010600048d28413021202442cd81df0ee611143e94083802a102420980010212020c13880b903170e441a4870081730d049af40838122020c00080150806105420481090122166c40a824304f2543c13487050769000600a800706be001c04882f30212166c00a947b069218741618409082a14a410a837720e6067c9598fcf0172000432e822b20d2091c11c81cb0316065c82981f10e7108e61a1804b0769000695990730b36085440a8363296e01043f68000833f001c04882f30212166c00a947b06921874161907308121054294821506ee41140fb839f0cba0d9421e8e2f09aa08e47e7818b033e02e482982490e7110f600d834309aa09ac1da439fa0e6085440a8243296e0304000c00120a50e463a887290b1a29242b08d7c83bf001c179856103be414c0f8907286bf185c1b7843c800300047bd42a196aa11a459f4109802a10540848403002908f694c8d6a83930a849f194892369064625b8b19256a31fa084c091002a0424209823d000e1874163859b010604bc0a38019032207243db423d802a0244084812f0216051a0efc5f30fe1064699b80eb246a52dc9158dc6821300540848413000e1874163810106920bcc7ff87d30ace25e2084c09101060054003819127021adc2098109000e15943128791028a1bd40ef85610ab208f44eb41df888615942b88567138a52bc514419186de043c2cd812f185a02c42d891830aa21414a5b82bc824712ec3a640d1925e11c45dc40cda4ee1c841cb40918122104c00a4091832200541c8809101a21ada048c19101a20054066876507220242084c75b0ab2159c4ff4091955e0e7c22180910c66001c30e85f50586042422581df06461d6c2ac835e8213048c0844391a9060d046d785010d764d7a1afc5f5155e18cc26890f507224cbc1af444b8bea2abc31984d121ea4cec6d680e706be15842ac8a49143a1eac519435f86be159c7578b5e872318cc2fa835f0ace1ca456587a502910d7e31989c5148e4d5c4d540cd8322001c0689381002a0d7c2cb9483068214049af8409072212a406643918cd207121afc00701a24e0400a8409073e0332186c63527c611a46bc423d85c649342d2852f2716131a107cd4308d235d20c8c19101a200540e48565081233b410781ab10460d7c319861d000e0e442b08167061a17d411e846913810e461af86330356001c33b420f82160e420c8c0d1002a064422584b70812083a0c8c00701a24e040c8863e8cef196c18692e91681196e5e884691779083e55980072702279c1078a57105918fe67680cda38a03342b0820f144216544d6458583062aa21afc44b08d20d7a2b2c7670c3a1cf422140cd819a083c68b444388861a122afc61706de109c1fe88a68a074ec459e84b9165d12965eb8469178510f62db92ed0a9910d625b84bd17590fde25d84bd19ed0f3e25d92b0879b12ec49543c1897612dc5dc439fa656159c1bfc4bd096e286a1b3c50325ea325a1a4c0070e560dfc2b3834906ce0b7c4ef43858b1e36121bfc0071fba159c395436793e6159c622430f8b621542186d2cb0cf617d487188230a450a86319863517c908f65a38b0b03be2cf2068c01523e60342114c4bb097a2ea2106c4bb105103ae30b8ef081a30344075820d0ace12dc25e8ac3081a2aaa106c4b7097a269c20689a281d700540758567041a104c995420d8eca10340d8c4b7097634b2075c01501d606c425d84b1097a289c51988d5143906c600a81b1041a08a425e89ba84531824254863f037a19dc21e8828841b12f451041b1881a1d940d3c4bb096e2892075c015000e12ec25e80eb0eca2742068c0d103b62abc0d381b10ace0054206876515864ad455b41b18cb626a20d3c0150b1e164c20687651ad64ad469c40d181a204242fa8191155a)) (q (ReplayFast.packedGroup 6 0xfd2248c001024606cc11c44838b363aea225c59b0c120004311879304b244ec3348253a6ce094a1dbc3b700020bde1e786350c120fc42c68b0905ee319221fd27724910ede12c8d9701ce44ec000811b0b3e0cec22883b704a50c2e25e830b1611094e01d825305630bcc00742598c6a000435b82590562208c67683f48563182400086230f261bac21382b108e62aa436083f48563109c30480010c461e4c37585f50d821cbc1fa844b04c64d740d580b884b31adc31a86090002188c3c987910dd60964676843f07ea163425a935d03564e7ca44848284b3182400086230f221bd43c986eb0c6a109c36083f50b16163412c8b2f1a0a0a149ae81ab14364e7c68382a583a20a9212cc1830d6e18240008259265a1adc31a8609002a00041588503092231a2281c63508e60fc42c68c6b108a314c0a380f91b5d0ac699686350c120004158443f8c12188c3c986eb0c6a1a9494c83f50a0606cc757843f1a591a9631a8469262e0fd428181b30d4912d65958469165d096631a8623096a1e4c234940b04b11b06254931d2649120e14286f509060a9235bc61d05861b5a334c6eb0c1217d4405933b01ce0c8c7578df70d69139e31a84e684b317d428f8259097231a225ac63518ea31942c684b507e119760008aa707e118be2c68c148c4b06ac952455f8b1a2a022a4c80310dd139e2c684b907e9126617181e888970004225448399e2074450c444b94da0fd2172c3d92a260b9492d43cd9622522463b411b8c12188c3c986eb0c6a17d408d8eaf0b1637dc28f832309624cec58643b58c6a19721cfc6350bea49d2158c58b07e1020e214941f2321005636d8015010624cc23c847108ee2e8c5df8bd30eca131489d839f17621d4c1918bdf24fe2f62041c0150db6020c158897d12ca11a4209898a8563182400a80010c461e4c37585c701a3365c99e84c68107005430480010c4a188a00ac6db0002005404182b1079a0ed4495846d124e03442c6840712510ac600a808300020ac40af89290b1a12f41dac54512690ac600a8083000224c4158860512690ac62c586351bee0fc419184b10cd1020e00a86db000211e42388083170e034415883b50b1a101c5d443b5876a112c26c842f17864b442418bbc876b15145e140838db611dc23c80150002020c0af83b5098a1d4c5d385490e562e5a1dac15f0c6a2e7421a8bad068216341da83f10c0e2f42041c6db08ee11e400a8001010644ec1918499173e53bc5d34499a2760c8c2fa8765073e4e043118df70f2647d45d740838c6a2f3c5ce80830b1612a410183f10646181c1da8bd0890748743c881450f2645142d2858126061b3c1cc84830f0a49ca24acdf70ed2181457943078a8a080c5ee40e590164cec07383230ed1020e5e78b9d0b16157c3bd8f2317a1005631a80010bea1824041801501ca188c3c983070b1e0fc425d858f0c6a1b04a88840d12ed0c1e30480010c461e4c375890b2912240a144c6090c6a0fc2072c17b0db611c400a80830c12000454586230f261bac3728b0a802b020c3048635000217d40728015060e188c3c9842702be12541fa84a905120eac228932709ce47d44b744958b1e16344844307802a039404186090c6a0004482858f02be12544a5401581ca020c30480010c461e4c3b086eb084e0054877935301ce0c8c757870c802b182431a8001155e0fd431187930bea00546fb832326760a268fa84b112d9039604186090c6a1b6c000847908ee039414484c52276057c3a9826308a218bc1f842898c12000431187930c6a17d40af8aa9051247d465542898ea612a41fa40e58c12000407286230f2205143c986eb0ec21b6c23c82892276365c19180e71e2e3abc5908b63073e49342d28b5e85131b6c000870281cb1b6c23b80830c120004311879301ca182431187930dd61d8489d8d970646039c78b811b9d5e2c42072c6eb0d6e322a041c609000217d404180e5023612643118793051247d4206891685131824311879d0cfe1e4c37f86eb26ba3abc0d581b312f2167ca44803b254a24ea0d9c6090c461e4c3758eaf26ba00e43c886f5050a4d8c8a286350bea162c27c89ef1bee06cca6e83f50f160a24258830689331824489894d05ef0a1437c411b8c1200042fa86230f261d8408d91f5122e44ec0af871282371824000828522f24532072c0830c121b6c00086230f261bac072811b111e5224394411b922652244a640e58c12188c3c9863501ca1c1c25484c907ea163440e40e58dd6244c4a88eaf0a0a11cc07382f70236252a041c6db0002020c0bd84710c12126458540838e161b6c23c86090c6a000426286230f261bac041913b1b2e1d4c0af845101ce18bc75780e507e9020e30480010c461e4c37587610bea44ec6cb832301ce3c5c7578b2101061ad2385c6db08ee11c430480010e16126459e470b8db611dc30486350002188c3c986eb0e061c2c25484c907ea16347588b2e8e0711dc31a87030952132494c83f489330a1424c472b8b1a1512394c46912391c1e30486230f261d84383891d08e6109c48a83ab06821c4e191870d9e2e247a383c6090c461e4c37587068e1711dc23c8753163e1c1e9b08eae8e0711dc30486230f261bac3b08427114e0eac07383231d5e3c5c5aa47018096464a312c7930dd61892377cd3914561a0e0dd92ca8b4f) (q (ReplayFast.packedGroup 6 0xe400a80e5081a018431a81098a8a0fc42e28af311762f0a072c0390002005420680610c6a17d49d48793243a2bcc8bc822e802b0394084801500720f041a384b7267612c45e2414987b245ac6d280f901f6311a072c1090c8200e4000861d02920394221827929ee059a072c4b703be2bac25880e51789052632085a6821304240a48015007206445758bb90c3a52bc9c292350cb6059c15187930dd60c6c0d591cc8323052401c86b708d2060c5c34109829200e431a80010c3a04240e482790b160fbc0b34149802a057c00a8039000204240a48bcf04060c8c89a414988e606442c58765173d042601c8635000247042c5849f1719005601c84350072005414482590b1a00e40008545094900560008039033e18d400a867723820a9c08480e7101636bc6d6832302922e5c2398bac829318d42fa82e514f22f141d08148821308bc0c18aea802b000400a8039033e0a2416f8109175a11cc6d78b968213202c31a85f50b1a14841f881090c62170c6d78dad06460b945e283a125f21dc2172c6350bea1634290863108e60f0c5cd42df8c6a039c07c81090b1a2eb440c8473028e2e5a084c3f1045e181c5758aef08e6042457142a78c6a2e2c5c28ae108e616341178b83054b039c6d74289800200e431a91c10b1a4a320cfc039086a067a12ccba908d22eb20e4d2f71775067e01c80610c6a00040e491c1033e09e410183ef045e11044e941c98072018400081918a8a18d45798307084e16b411740618b1616345d7403980c2131c000935d007206d43048285229a064407b8a2a832301842638285000218248a680e71b2e072201cc061098e0a1400086090072453407381c901ee06420f4c4bb0aa1072603084c70c12000431187930dd64b2c0d58285229a039c0e481e9085a45aca44855083d3018401c81c9098e182400086230f2a0a148a680e70f261a8437592cb035607a4144858522d60962144c0610072131c30480010c460a148a680e70f261bac1fa828926d60a94a448a2a854b182403080010c461e4c37584c700720a148a680e707ea0a249b58637146e0184263828500021824997914c85132b1455f86c310162ae20f4c5f51526323c36184b718f645ac636944309160214642849306460f220c8cd971571034631187930f2a1d84153403981a208540308609002a00042638285039214241728191229a20c430486230f3a19fc3c886f50f261bfc375935d050a453401c82df213a0bfc0f4869c8323005403080d1098e072417282850c1200040c841c980c2131c14280d10c120004311914d0f261bac0e480f70ddd07263048001098e0a148a680e721dd064637c8c7a81a318240c880010c461e4437a87930dd60184263828526ba06ac06881c929124e7c5158d3f27e6351a0e4c6090002188c3c986eb098e522437740d18392182400086230f261bac03080d084b3522490541c98392018400084c726ba06ac3048623050a1e4437a8259273e29041528d7084b3060c0c841c980c206440e4825900c2000426386090c461e4c3758d110d06288212cc59125a9072630480010c461e4c37584c71d5e039c12c822b03920fd212cc6090002188c3c986eb0ec21e54213880b1b5a1b0419183f5054e49520c8c19100c2182400084c7050a453407380f71b2e31ea0c8c061191e18740c88609002a00042638623050a1b0c8a6879918f6039c2f38daf1b5a317c1918473071a0b0c02c813083671734224419180c231b464b80610b2212f430484c7050a00048a683f101ce03dc9bd880b18f5018630480610002188c3c881450f261bfc12c86350366057c144840d05ee4b840c18ac9150a0644a6e42f78c12188c3c986ff0c6a163c8af94c307e90a2612c80610c120004311879303660a243c881450dfe1bac31a818329ba52242068afd03222d72144c15f007616640c1840d0c12188c3ce867f0f261bfc59e8c210c4a4d72120c07f00f609020c8c191213906ce12c840d0002096403086090c461e4c37582f703660c2c144858b2912481a144c2f703660a22185c0010c6a0fd40c18874836720fc0d981b085ef182431187930dd6109c2648453226a039c1918eaf1bee481a0c8c5732499046e228913a80c30964206811b04b20004304815f0efe18d431183f10f261e4437586ff028a0644030866b1d4e22049fe40618ae60184a748826832306446494061961631fc030885a82370964206811b00021dfc31a86090c460fc43c9858b0dd60f3208dc00104b21324213811b08a509661db82590c6a182400085f50cea116417b86230f261e440a2830b092212d425d823909324afc9ae44b58c12000431187930dd618d41fa865d291229b2248c6090002188c3c881450f261bac6cb874701ce132c7578e3b14da4fa41fa430b8c12000431187930c6a17d439784b509210bde00082f7000209641db86bb0c6a365c073860906160fd208dc0e7023512668fa8cf7253a33c2225c4fb0b4a14f21dbc44b0b3e18241db80010c461e7433f8791028a1e4c37582590cea1164129849909ce140c334d24d24324ee2281d4891671126630486230f221bd43c986eb0bea47d467b8b2b09322862129c253227512d637587612276365c19180e71e2e3abc35a444b8c12000431187930dd618d42258491096a139c1fa858b29122cc225ac635262e) (ReplayFast.packedGroup 6 0x340c8823d18d600341858baf000e48741678c14861718cc18593a30b123abc37486eb028a1c4433a86688617039c07b8d9719dd0b3e3c986eb0dfe039211ec23d06fe0b3c1cd800d00020644995854506150e6e0008191001a365c08d80e7081d0b3e167837f047a0644006858d25aa00046cb8d8501ce443c620437f800206440069323086215145b142dd822213641cd423d86fe00040c8800d024608f4150c2a10a8a0b72150c001098e0a84366423d8322003411e843086ff06440068123079e00041bf43cf8002064400681230862163469c8319082605ca1bfc5451a7a0fd45b142cf801a06440008c970b1a529c64d420d80760b6a01cc03928a10646106801503220fdc16794f706fe0f3a167c3f7059e064400a8007264a151459c43f783220b3c2c5928e8323064410682cf002a137c59c84c5000e0fdc258811b1a050fde0688665045d064610682cf002a001c90e87930dd61bfc1fb8545243a1e4c37f86eb0962064427380e504ca3042273c265033d0fde2c584c718da039460c419183222c245f5932f221d083610683f7002a0b3c1068b39000e137ca7b822f01ee286226fc58b1a3908361678015000e137c320820d0471137e90e87930e7e1bac2a2858b098e33cc24cc0f7053214448e4446f810a3c0a1e7c00708dd0b3e1678015097a1644a7b800701a208bc19180e71b5a164400380d10656151451742cf879e00540038591059e12f42a280d1064644ec96b446f81a21b4411742cf8b2208e42a282cf01a10f3e00a83cf0b22001ca7b94a716310f3e1e78015000e12f42c880d1064626dc359822e879f00541e78591000e034419589f681a317d406885c10b7e205a218c7af166110ae2c9859114c5103e162822e87eb03dc117c22f0b7e172c8a640838982020a1f9c42b09bd0b4631b82d0877f18d43d541a9881e4ce209cc59f027105960b281a887371304322880a863311b42234313850a0a1c4e5430ba64e34543368d6f04ee1b541fa847717ba0c1e088899285bb19b42838d3c847b08f43c386c3262d0836a7b820d0a890b3e1958b4684d307b421883f083bf0cac1938cc082df0324a08412783760c62037c5ff0c76200c214933b0d8e01ba006d39f0019016e165909080730114134400d80b6003401c80b9002a044410087c30c920c4c9af405b80720b3c00a400d80720054167811112b2005401c80b902224b1c2808597000205bc01d81df0a8248743cd86a9059e1874165933b001a0b7435c913f00b6171c2d287dc80b71f1c589830b01de049c02d87d283bf00ec2f28597069a030c03f831282df0054000921d0f264b1c01c82cf0bea05bc183839b2676077a1d9c427077d0c1e2a483068737179418941df83be0c1c32084e6860f18cc23741df8c6612f4237416fa43a1e4c2fa932d0a8a510c54991f51511044e191935e8183308c2c68c0e807300e4a2a80150c3a0444165803b0b3e1b8c03d80c1002205bc08981df060d05be01d8541001a05bca14915304750c1e2ff811300920e6a0efc27f0f5100e60ef8ced0766000401c8ced0a7a15144ac41df8b2e17fc2af80010826077c24c830683bf15442fa862703be0fca2afc2db09491546320853c87e70fcc8e0937f01ee349a183d36d060e181430383f716ce141c6a143078bea188c0ef83f0807300e441183068a7b2a9c2238a6c860f0c1c1f843b382220052189c117041f0d3419d820e84cb0994405933b06260eca100c4270401111e07b8e9f088e1882283c0f7045d140e62392c689f7167c12144e799fe0cd428f43c7897a0f1a058c16d01610bde23482f6896b186c2f882ad001d09a606182690142084a252c6750685127e2b28cc108e225a224cc26308da2a9a24ac63f288a157a248c4bd115911ae52188ff08d628b20d1c1a3188e029c0f0400b80fe04bc03d800a88df16148e0445998360e846184453897a0c32005c00b02a6527a228c983074225ca222cd131ab20e846c1444398de32841d08c8688830674283443f897a12c4680443d81961062102c13d040901a604e8068886b17dc38f422b81ae00a20efc22b0976077c3c944318b820c32216c4bb1135072625d81c8879b164429143c99a8a35042d28d488187030c11d43b7897612c4694438d82fa05ec6484353931a060c4ab43438c761e3219ac4b1096e33e2186c5f724e10c2e4a784cd12a10c1e319830c85ef11c44c7425984b22952172c48d1f0d0b7e820843100510a9e9f88abb08de243a151c0ad0e590a261d58659077109e6027835284b701341aa41898176062212cca23074228e2129c5f7066908a684690610a664252107cc4704b5077e8fa8342839312c4695419f897a159a0c8c4bd0962319a0b3c4bb09622cea084c4bb0962348a041c42901060c4c22a40398c0e18141074015807200545c88be5098e000490e87930dd61bfc5be80e5a896052c909406189b21e14217843e802b0054030803901ca103411440e5802a10340008039002a0184072863502ce04242c68ae5172e11b4a57416788260052072c635021216342068ba880c300e403080150c6a00040af8d972276039c228819b01ca1624129867681cb08bc2a28af280c3018432080150c6a00e400080e517ba48743c98761088a10f2072c015081a000401c801500c208a46cb913b01ce0c8c24a40618002))))) (q (q (q (ReplayFast.packedGroup 6 0xc74864802506020eac1ea8fc320ae0ddc04882b501ba4172059c72101660e547b3800b006a1a6c82b905b009a416404880d31c5e3f0a059c00b006a1a6c82b905b009a02449df876d230e41647178fc301a601ac7b3400b806a39e473d800b20b60fcc059905707d644d419e804d089a0f441a390c521ba0bb41ad803b0e6e01ac7b3905f0ff20312059d13520b602441e983cb1f8641640598129026d02ce0698f66801744d41f9905b016603e407d84c907a60cf41e5834720b204a47e180911cf239ec7b3800b20ae034e1c080cb86120f748618722801719441f590c521ba16e42da836300162102059c651099239e473d905b226a04dc1e9833d07963d9c7e19059005a02cc82b90c506b616e482f87ed018b0e2c0008a1481670e0418483dd2186017a04fce85073502460bb8f67006a416c09080cf1fe500d606580c5019241347e18f67046200d43938134806b03247b3803520b60e2c82f4035806a0574029c49b202900d60628fc302aa1a3434c8231027e41840648f67018a3f0c065904d013e00d41dd80cd019603243f680cb209a03147e180c91ece04fc83082310d1a1a6404f803501a6474c02980b311de024406d904b031e0f8c06ec14d1c7a405206dc3bb0146475439091b72676415417c859f1b4100d61198035042a086481986632095034e06480cb01a61fb420b824681a7032420580cc813f1a3434c80c91ece03147e180cb209a41640699057013e0e3c3f69055077a1e3c8658035042a086428490330e02412a04fd05901a6415c09f90611cf239ec04f802501b6037429f409f81923d9c0628fc30196413404f8727048e05348b79014848f416c506845f09d24172118c0c91ece05de092905a827f416c09f90550196413412680c91ece014c0628fc3005a01cc059838700be1a2c0bb905d07ce058434b4177819203147e1813f20aa3d9c016838700be05dc111c14d202905de34580cb209a03247b38053018a3f0c03981770b62414c06f8e0282ef027c050809d07ca0f8482b90591e5a12741ff90e0827f032c826824d01923d9c02980c51f8600b403980b31cf239ec09f905707ca416c1c0805f0d161a4c8ac85b10d2e1b9c829816102ba417480a82232066087c0bb8f7304e9088e06f80c9013a088c38d861b056e179c43d422381be0274230845b06ba0c04347415582aa3fca09fc45f01923d9c82d80cb209a093402980c51f8601cc059905d09d20f9c0b0813f029a1204918901483d33894711865e836309cc0da86410a321e4a0d3c2231d561b6209cc007084903a6923864480bb20fc0d3833f00ba06c4676840901d20f042b48ea103d1017619f8139002a017209cc42d067e0f043bf82e3107e0a1412381a71012139ca61823104e20d942d182570271091e67684a91a4218ec6d9423199da167419f83c10eae08c40d59113048d0cfe2168d210c7633b4254833f1b660174003921d0f3a19fc1a584e729861dfc81d81a6869733b4690834b036218ec254833f1b6601742e9883e8697348431d8ced10fa17fc0f4864b048e4ce427e85f3266e0d2c1d193fa8c97348431d8ced09520cfc6d9805d085a169444685c68ba754740d345198d3e1bac971433f867e00ec273433f842a0b6a06ac5e523de167ca33841f067e0f4c325851900d6174c05080d5047d14661e5809b801e026c8b88010828b32740a281831ae505160a28a511b16327456a827302f626545b281b5262604445f044238b861c220a2c145193a31241708d8a868717e42114145868614646a08b651892168c0a286e9289105160a286fd290a04cc09e8d5f2322132c3378d8a8a332d9462494710dd21bf4a428133027a51346af43438b3619d42de8c49007e32746c58271242a1c441a18d5f0dfe04f4a258b64868719d42cd803b06850a5ea2b865e83670a5c95386f10a32190c0d9466b81ee2f0224cc01b29a10e160a68fd685df535c14e94d526a229ba14eca4b29aa2b3a0c0c38515a1001600e925903020ac400e8025004e0e64a16800505de0dec1374181803a4964179818105390fc629192ff07e10ba639f86eb29ba12ec24c429f85d20a7a334c0010a89199600091d080d3005c03440e58cf619f4072449fa276127a30ac1c3038200a2160c2c10c2a0b2a32ecf7b20a607cc83f465b8b2e48fa322cf850c8a07ec0f9904e8c8b3dd40f88f688c7f434427f928487eb0fd43ea8b11036a2a422d7c5af0aad18c600382688c4b000430283f0877f12bc1df40b7816e434a304c1b713b917c62fd915c8bcf116c230819c8b9b12ec479405780a6015c7be43e3a0ae0f8c82e45c7800e1b3a2d6c12f010201fc8cf88de8b4f459c8a9823e844b09cc1124589822e3c1a2c2c4ff0acd135e99b80290386135a2b3c117005115962cf850103820ee22afc3411b79154605c8daf0a931eb491d45418b2e520c6d793010dd914f60a4800c86730ce41a590768a2f12dc521451181ee28b2283c0f71575139e25b84bb15690fde1fb88e70376240a26fc13d16a11366563817d121d0c36319830c866b12f419a440f896223d21fbc1bd27950fd628486bc879f01fc03d823e815b02ac05685b285ef0bdc9c7439b8d1e0dfe013920886170c8c28b4191824606ac86f4123801a064411e8c6b106600340c8830b058a046c091430b847a00340c88b311a2a) (ReplayFast.packedGroup 6 0x50d4242409b881a104c2cb8675004213cc2628649008617fc04d841f0ce60d440ba813105860acc15487168137104c01084ff00d713f43be92368087104c010840d0b2e17fc33a813b090a4d7c2f285ed0bc2010c3a387808043165c2ff80210bca08342784021882e1034010806b08264ef42cb85ff090a065404d82db09e101ae20b84db09ba30b420685970bfe19d427780fa804310349de85970bfe01fc00b807b013a104c03580210076108404d84f0804310343398ebd002e4db40108151038a003446b88e51116237c408885f0bf6034a08ac58d0ae103fe26385a516d903ee01d82971bc22052079c66b15e1037e26284a9093e50849f840dd88b2313206dc4ff0771019e59b8b6d00ce2d42069c5a50c1616341df911905c230c2067c59509a1032e0d58122818f0e1481240c58056280a05ac0151726060c5ea40b3a9a626cc4cf81bd13ad02ae1288a4d15a206d45b140a78c122f6a04cc3f30a85024625d8446811706ac3184067877e131a031c1d10011015600a80010c3a244c1658055273e411c48f83f70b36249490e879d0cfe015c2d184c312220b8490a907f04e250a40454055898e06ac02a891f0b1613e4332892480ab187400082cb1dba3b7c00a89130f7e249402a85a300af00b44884055a672013c27e82350c32130c2a6854f038a0c4403384330c29011e2f5851d074d011602286710d620116699801518422cf463a8d311a66001c02e8d350a8a43e42b9802d85c2171a015c1831485004e2c781ff05160a7a001c05701d600d400590ad0bfe0ddc14d811700220024022802d0026001c3f081450a66024404c89c700aa3f1479e8fd303b2011c8b180290d1600ac02580631b5e000c0798a2c8133004c02b8009215a03ac00381450a5e002c3f681f30b6e3e0a048c117006a011400987e10c2a0664108405580ae002c009800700120a6c284837700aa3dbc0ec86cb0afe15ba02ac013000e14241bb87c8808f186c22e819c802700b402b80090536002c1bb8f810122004c7eb805520dd00b60058011006a011408b861b0bfe011c62381b9038a067422e808f072d004e048800b1f02015c01a804500120a6c2848377033208b42c48fd7210e00b438a924521961a2c3469075211e458c293824903a6004c19783bb0c7d0246088805700161fb401a8045022e051c2a88deb229e0c9202ac7330e290116088800b00ae03ac048800900fe04bc837824f1f0201ec7eb80b500fa4094040908f00aa42b404c80450b5a467c22f87cb2122424c23b8164813302a4053805701d616ca048c081025e01fc3f388d30fda16dc8cf4057806a002c1bb8197012214a41b7839100ae026403e807f00f602040978fd71f0241bc847908b204a02d4a6483dd234e0aec83f816310fd02662ff809109fa00d40cb839100160044a018f072671024601a91a52252029c0cb858921a200d48d29129014e065c2c28117008e012c0558143100100d6005935f258e4e7c1a28035013202443fc81170345024604c80350016024415781528123024401a90ad063600349cf8145258e17942f5800b0bfe068405980a70152237c2d985a503f102ce963809926be0d1408b8c468133002c01a92c70a024e7c0f185830ff102469af831b001a42b405c8d49082601741918d1f1b1a16345b680f7068500d6856831b001a4d7c9cf8345082602444d792c70fd6311c2f290c50e4210542019237022a037c6168193062e00d2048c31b001a42b451180b9145a12e42fc92c714aa4e7c0a284f514b21694511858d096607fc4f84067a7f614ea01ac03b09f5002e01a831b001a42b42ff935f258e4e7c05c83450bd617942f0800b188e045c08580d729420b1c03380c7087640fc209846b2009002e01a859706360034856807f003e01ec097842100161fd4096918c80bf04bc04082c3002a423c45788df0742222a029c015007900d601a804100a6311c1ca90d080a7010404e806702220bc201ec1450a4a00f2022d4a3045100f664f907e806b042c02091d8801710442428345031a0274623400980123fcc0a580528013002c004803d2276035c005905520b603fc7b38387006900f6005905520b6002427280910d2214c489d80ff1ece0e1c23f800b001244ec06b91a1006f10340914035812200da019c03300bd002e01a844f0016089a01ac03520ae416c88e8f67070244747b3950f1f86013404887230d2214c401e84391bdd00f682d800909ca024423d4035801210340058227089a431430b804d001239ec316867506b202cc0d4400b8016543c7e1400b81b2088a004c09900160024204803d2509002600480451f85002682f812f006a033c0628099072e3d9c82a9059060a0ddc0488723016a0ef43458233219e1a0410a85090a1e40cc02591932096053410c8009202a4134830816904c20bd2022c045001637ba062c09906ee02441ca838f1ece415c39090592a1e032c7e140b3825e417a04cd05b00161b249c880e7270e02649c291bd050a0b9c757409980161b2482d811108e900de39180991f85002e01a800b016641540629059060a00dc3a1906320ba415c21c809120b60de415a40378166031482c837720aa0c1421c80910ef60f547e18037077a0cb438c857b22b21a54a4d872320ae0e4c7b340c5a0b6002c01a83e9083202cc21c933b0762)) (q (ReplayFast.packedGroup 6 0x3a3403d40698bca186c0518dff00220abc2d740478c92109c1b883ab0222011c097806904dd011e21385e50222008c30d81c30bc5007e0888047084e1d640238d970072007a023c59b039e011a007c01123da003a023d13b00724cec0d6801f09920222001c003007250ea001c003004601fc72384ff0072044408b8047098a13244658615003d011e011842700fe045c723859f007602341d380470482083a046c117022203f4025813680ff19243a985e523d2035431d8023084e18041d59367001e01ee25a9127002100e608882010c360afa011c5ed004652e4011828f051a17a430d803b084e180489a8dad0756027c32c80388053313c0a2935921ae019a011c023051a0a3c03f807b005217a4107837f066e00ec13f808c80ff0a3414780990bd2166c05290ad041e200c088807e814b0a3401d86e30046072a04cc03b084e13242d0809907b23a14a28407f851e17a401d820f014a0b2c2d3807e80470a3401d804f023d007e09181d08033009400c801f0046159a0e8c38d06a507162ff8339103d064e0c9802c810313fc190407f825e020403f807d041620ac84740359d2e00d2075c0eb055e000a0d1c1c5034501261a783550092121a0e2c1d505460dd20e1c499009a08aa0d1c1a3020106ce2c8832b0365070625483ab00b906e699d805c8353484c09041a3884e0ff20d0c523086a19ec6f34193894204820c8c191128200840c94191928e2514000921d0f2618cc02a801505d224ec0c881a10b16250a0c9c193024106864a289470c0a18cc0d086d305ba04820c8c1911271068602a893d096208bc07390ef063d06662e28197800e188a0cac4f70d0606ec2ae8eb68327060c49b418f88521bec132418d8bf6081c2b8852304e206ac33e9223047505de25584cd275905a62c58624812f025c006408ba15a23fc045816911f223f400089010c0a37dc19185cd01164cec207408ba15a23fc0b488f902ee23c42c880150116048a0bbc8eb215a23fc0b488f9002a001c02a8639050e05dc06890d70646039c8b4883a82ef05a447c858b11f905a601090ad11fe05a40af800d000206ac48088ff00aa3a8c47541758356039c8b5800c82d323fc47988f70d860152019c387006505962fb82d082c70ddc15340058c760014a2c415da15a05420aac5f507e1054650a800102a1054e010813a82a326e450a8a17243a27d416789e282970b3c62a414999d233543618cc0828f1b0c5ff4143800e487209dcc05164204ec62d817b12c20e945cf8cdd18b603943de813b1c76132c507867103063334279835b097e335c1028cc48277337466d8157000e3a8c88781ab01ce048c8779194818f017418c8044805b131c0168b2f0b1a050c5ad863502762d72016c14316b6005400080c7098e18d40168b57161e201c0a386010a722d542c5814923824d2c31d83af08521b1c405875d259d052658f8479022224720a3c61916b62c7c09f880700ba01148de82530c4e2d543c985ff09fa4ce49cf873f23de0c8c19c81c10752514a0a1c02d25b1031e263814316aa162c27c8b5d0c6a42b45ad8001243a19943c981ab018e2cbc3b288b0828700b45ab813f100e4cdc0a38117072100b68568b5b002a42b45ad8b5d161e131c2d2802d024104fe09f90ad16b504fe0008a69098e04840ff8b5d027e181402e934b02862d54405862304da20dc3c9414394d204fc02e934b0852496c992413f898e163c3348b5c82774c943124137809a4d7a09ac5f309ad048609d8120823f012437140d9823e036402e8045282a00042238afc81b304d48568c3b01b206ac0068149026e24fa06ccafd215a30ec60189e90ad604fc06c8c370c0e18843c986eb0532039c09a8afd215a30ec60189e90ad604fc06c8c370c0e18843c98c3921da141460940d9a15a30ec60189e90ad604fc31387930dd62bf48568c3b026a13f406c81ab0242186460189e90ad60a4c14182eb2a3214e461e8c130e5630e2090d0ad024104fe08f8c0308f224fc088861d024104d609a8c3b002a04ee09b8111127d04de0bd8bf0826b0d6c6018c3515fa04d44f48c37026e132495d855b09ee4d8412541378ab613dc022832901ee092a09acc03186a2bf44f48c130b220c9c61e85690376146c2eb86330bee12442694121802a30ea08fd0ad187503ee78a837d1e09037e0008144814f029c53e40d99b4a0032063c3bb04790156856805480af442c160848e80ab248c02b80551241015e2638923002a244c49285a500ad026e2be84c680d74ebc5b680ff162e21dc5814021881a17fc2cb8021094a1e1401d84051c51016ea14881480871694225862b24990086339806b00b6103401080c702f6110a010c597081a48fc02d806b0086008433a809b0e8e040421d8f4a813719d42068021082601ac02d809b0b2e48fc06c811f024a1d1c080900e81b310fc4b3899912e6260c4918389071616341e187350e8214d43a3897e8137026c03582ca8137010c2cb840d247e016c03580210cea3e0484780c7023e026c80340c788a2266204dc7470201016e035840d001a000402d81c305964a7c1eb900701fa0364063405b881a00340358549081a0034209805b2672365c88f405b8826000433a806b081a165c010801500b6000427984c501be0c548628f0a80d7165c04d80d30042104c00e806a81a7) (q (ReplayFast.packedGroup 6 0x1be0038627032e16fc90e85f501a2000c052815f012e06ac0378473027e2b2468693270186033a037c0a501a2065c30380070c4e48740378d7508ee0352037c00701a2029404b81ab02be000c0cb85bf243a17d4075806f196a2ca426a80c3019e2a9206ac99719c6236c2a040a581a2000c0038627032e181c90e80d508e603740528ad700ce360206ec13b00ce2a9206acd6f00ce2b22052c54b06de029408c852d0152200c27140d1800e189c90e811105ed032e300819d27ba43f41d640c3a1ea1e540cc8292816f05542df85cb238501c60388fac814b077418740998b260f6a046c2851be501a6034910d1acd022603490ad1acd01a65a98089158202340348d5a811b02346658099000202c469582a5013200049ae8bcd011a332c14c867b0f3a188c30380eb1ac1026604493b71581022600080891ab6029469586c3013102c607b86c30532075c72040a5811a007c6654089841202249ae8d2b00062f32046c08d147642b46b3856b0c4e1e4c3b080a51ab62d4c0dd91171ac9029664480210306354a046ca3b215a359c236856b08e634ac6a98d9722762d4c0738323011a00548a18003158102660108d52811b00846ad4089a15a10e46958b5301ee07246b380152926001c0eb822f0c4618f41748792810b021410e821f1d31021672682191ca101fe30b8fb080f714444e3407987da02c202ac9571336064447f805505c20a1c404890f059601e402a897f03a204041af80211332162c4c84079804a074203bc633044901d659b808514dd01ce0c1802c80e301c4044808d111201dc3c986a100ea01cc44c4077811a01ec04c801480eb01c4044808d1112164403d800100ea01dc3b086ff00f20c8c28985cf05b220e203cc74f00f236f403f407981120234444807500f2106c21488ab095e125a03fc07101120234444807b002a000403388b50fe611f403f408d811201c403d800101960232044c07100f60054000808913de1dd43ca86a30286189c78b8323226a227c23881110f9d022603d801501121e4c04cc14311c1022637f809880ff000c44c4071811201c44628021030622d2038c07b002a000403887750f2a050c0cb8627119a181c3f280b700f648d40af887908da227a038c07b0112005405287e500ea01dc03880b7119a050c03f8792816f01ec00a84fd273e08d403d800100f201dc8ad865b20e101c603d8015014a1f9403a807700e217042e781970f261bac37f80b7273e06ac16c82930fed02de0448077119a4ffc417407180f6005405287e500f201dc2c385a300e2233405b8793028502de044807500ee01fe37f82d7105d01c62cc807b002a01c427e939f267201fc06984c303890296044807900ee47fc4668021030622f204fc1ab0a7901ce03c80730b2221c204cc4c7237220e2046d1171b6e27ba044c7fb00ee01d40449203104102263fd808910a20084046408983561fec044808d90aa06ec3eb40898ff601ec36188490a7a05f43e040818bee0f3203dc07b0ce21ac403dc85d00f6060c45c407b8042232446e89ef0ef219f403d407fa40238b203dc83d2372203a035c1230356170468c859108a501a609c801480cf00540038593084a01a40db806701a20c8c00381ab00ce048c89a8349238218e44da4069802a001c212859304d2019e25b802c80c7180423a8ed6808f06a4016402580421034008c0030586018c00f8047267e0044001803b0562133a008c01f00c6000c300802500ce004400a84eb269e49749458237028900460268617025200442f7404780c6011c00f80032276009407c933b00ce00e492e928b277e44541938fd1029a407a033c01500bd018e00182c30006011c031801f1b5a52fc40591151001018e087942f0592200202fc17f18c1011e135950f1b5900a626f8b028047494c121401f8076007c26780290072008c0e8403980060052014c0230006184c1fd4025802a0742011c7650076109c2b680230ef636b499d865925de00941e780390766159401483d50d5900e632c803b06d202041bf802987aa090a013c7eb00c6206a012c02506de008c6d680e70ef6193c99d913b0eca000c1c986b104fa005416181e500be05142a09261252e00a429282f300ce19741894025804636b409483968047063c3b2841326ce00e4013802306820c8c213856d003e000c01d8601004a06942cd80c2804b0cd409186030c26185c012403986660d0401d803909061e0a01cc027084e15b43b2803b0cb2030c32c94510426028418b4027803e0d04213856d0c021d2c30b86130c061d940c793670006008c1a08323002a10fc012c145252e498429282c300d641ec12c8445016e0372011c00305e5007e00187650c7619243bd93670561000e213861b0046000c00f8111004a179436285e2804b007c30080030222009430d84270b5100966d6804b0359003e0888601084e186c0118003003e003c01c8025086e01b4137402586fe1102007c427004618040078dd5003e000c01284c904f2000c00f81110d8a36b2012c00f0c02186c00f8427033a000c98f81ca801f044400f804700d2007c08884270c92000c0368011001e53d415594f1074d003e00f8111084e19240238023000601ec012806d004e1794323861b0076155c31494e30f4e08fc1d38667001d01ee2138649263e17943008069284e) (ReplayFast.packedGroup 6 0xcc01f85ff0cae18041a783d30622096c984804900a201ac40640338baa176c232803f0ca619342de838f082a018c086806500663b0c7808f2f1dde07ec0c24065855a0bc410d4033821a018c20a8413007e194c32685bd071e0ddc01f80bb00664c4475c8eff025e07ec092821b00ca05ac7714033807e00cc75f8f2903f604bc3cb821b0d2653047754033807e195432b864d0c02194c274812500660114016869101ee14ac07e80e11c160bf40f48e11025e086a070c60102560402031c10d007e19343298eb300c6105476b9279071e3b3c2de8edd006604bc0fd869304361b9c3708eca80c7017c08686550bfe19342fe86011dae13cc1c3838100c63b3c76880e10261045601f8db10cae17f43008653059a368c06b93c71bd6367c1218da7043e0dac0b1841300bd03f60b0818881d303a407e8da703de392207ec1f5094d03a601f8db11ca207ac73a4085807e02146f18dd7042e377a035c05f0c0201ac233404d8caa195c326865300be03d4074804d059a07a207dc533028903a62ff8601071e1c72027c04f007e17fc32b86010ca6071c1bf879f06ae0f4c011405980b203a407d40f587160e1c78240eb904a3bfa074c0e922e636fa074c37b070636ea01fc0e9007e10042fe82c30bfe071c72a83f501660bec05582e31d9503a62ea85dd0bfa03a412f825d287903a601f92bc81c70bbc70240e1809a1c7204dc2e1099a148c286870902ee19f42e2809b05a501c628f85230f6a01c206cc5f70a3e1bdc6d4405fa15a017c06c80e102a6038c2fa8575002a01843c9879d0a3e162c6738c5f01ca3022071c575098e054c0b48b2881c3017c06c80010aea1904070813b002a01843c980e3098e03a4a6e8b1c81d31b7403040e380be0384075813a81c3008406cc0d9095a017c00080fd0276036402e80f501c2000c30f40e181fa04ec06c805d00be038c03087930dd6045430780e921da039c0708298822b12b406c40f5a6ba05d407a40d980be036407e813b0bea15d407180610f261bac28f8263022a163c54d8a610d86057c54c4115827633442638aa10d86057465e81b5236643b2071c01500bd036602f80fd027617d42ba800900c21e4c375851f022a163406c800d17fa038c58d40d982be15e402f80610f261bac0a480d928e2052a08ac4c71812484c25080e703563ed4006916b064632f491e815a81fb017c2fa8575002a01843c9879501fa13442d5858b098e0ba40018cbc81fb017c25680ebaa3a0542074c4b7153503660a380d881c306d40a8405f964e318402f8aa302ba06d467482730d5e302a02fc05f02ae2c9c672813b0b16000c65f8c0b050e15d445d405f8042017a06ec18b098d03560229471024103462fa851f0c7a18d406884c681a718e42e58635236a20c414a406b88da01aa064c16726fe147a05bc5f50a3e02dc9bf40c1a132426c246902e817f18dca5440ad88da024202dc3df0325012698480488057008401540278dd618e42508684801718740058021001217d4001806e8017002401080272586000c00540278042002400192c3015a2292005c02100ba02fc06e802700b6002c9cf81ab030603aa02dcc4d0b1a306a005c1450c160b840058271242a429438883c90dd651c2005c03b266e167c02d803b266e00842cf80c101421db440a800b01d1030610981e1102a032432240ada75e008402e859f015a009a037c05d189e0184006879303561bac28f819300de131c2c6928680df00042508299106203042c6846900dd02b6920836d007b0b8401d818c804f313c62880d5110e3522004d3370b3e034c17982c303c6002400a8145004e00ec292803d20fe02b4297908129c60fe4616823b20e606ac0f880fc81a70b0c00a93370b3e17fc27e9339273e185ca3280d305e61494a78907f052204bc30a80e105bd02b605681450a5e420207ec9dd138e280c9e78a5881d704846bb81151a150376637858d1941035668f858d1b19016e892805a817f288c2c68a5480e3493471d83e705c60a1433f867b0d0e0bfc96590f3017e058403840d1800e02da067c6370b7502660de8098803342b463e8c7f003231e406781ab161627dc2b08ea317d9033e067804518fe03442668c73099642b463e80d518ee003424d8e1281ab006463f8c7b215a31f42fa8633019e017463c928324ea1e4a068d0ad18fa31fc00c8c7913ee158442d91e6819f27dc0108c77019e06ec58540cf8ce631f40688b8700c21e4c3b0802118ee006463c8559019d03463398c7d004231dc00c8c79024e2c2a00cc35b18fa00640108c77161631ec00a800100c21e4c3b080d5222d033e88b8c7a803331ec63f8633161601745f6801918fa00043128ea30b1606ac067401996160174244867110962fb40688a8b01ba15c42c6858b18ca31dc09a801906c1037658581ab273e225a06ac1bb13ed03462c78571035606f4067d39f18ed030e0168d77158e069c09040a58b2e1214010833102dd01be0488c0e80d301843c980070bea147c2a2863700d101ae239804480c301bc20680a50186001c90e806b00de0084313806100d2033c98580d1196a05cc6738cc102ca3032068c46d19ee351c0ef8178819f0084001913b039a048a061c06f0042001c313921d027611e418340a5882601ba035c1970c0e001c90e806f004236042df840d00d5)))) (q (q (ReplayFast.packedGroup 6 0x3c00a402f8076166c0248057006e06ac2068001243a1e4c3b08007058a00bc05b4049802a001c0888576805f00040038431005e3a8c3178c40806b012401a80070ed500d60338035002a01843c986eb009201ac0c189e080d712840d58096806b00d4033806b00da01246ae879d0d8601e2036c0490d8628ba035c06700921b0c4f24035809211cc23b805f011601ac3b28541001600d2035c06d0091019e0248183136d0126024801500c21e4c375806700d600b4023812101de128404f808a80d7008402440678092005403087930dd6008406a802c8093001c51e840d000e270c00a80610f2628742828a48800f005403b801500e2001c03087930ec2019c0d59117009233cc00381ed00c21e4c02485f50b22437c035407180c21e4c03381ab000e1d8488b84c7000e01843c981ab03da0ba2033c12300930054024800300e2020c033801500c21e4c375879d0092000c06982e900fa351a041c01500c20e7c3c9407d984601e6072801880ef000c0244071881a0172036c4690085019e038801500c21e4c3b084c70b16001c78b832300ce06e4036406780c21e54033803080e301dc00a84c70b1601242d0805700e101de01d804880e301843c985f500060322033c5f5019e00b2024c04909ca019c034801500c21e4c3758071094201240c189a080e301242728067030629fa036c5f50a3e15148ce40498a120054030879d009201b40ed858b0b2614241b38adb01ca2a1a036c06d05b60054030879300ee17d403840778c760142038c0bf006101b600a80610f261bac3b08795000e048c0d581ed00e2164428a851b0b9e0cac149806d04721984532406d8b2217d40364071802a001c09181ab03da01843c986eb0ec2142403885151b86173c1498a631666198430c819f0a6e08e2038c593295a10aa024c509002a0124030406d8646122c8d7803080d708e428f40698306297a032c0830925018e64c925d00c601a46c34063a4ba019401880631b0d01966c3806524b9018e2408063188501a65259261159e0a7403b840d1a2501965258b6118861ffca118acf0b36083402b406380623264170813d004a34ec5b0805981ee204a011c0230bcd015e01184a480a3008c12a404f80461b1a026c5f1274602ca024c7930dd6016a021c18300310106011810b08c6442201fc63301b100c60208021006200fc8568d58807f0104026803f006201245a889bf28f22ba41ad8089169a157402184c6809300c402490ad14710126018804f037601240208089081a18cc6b1843f017a13e469481050869013e2fb804d009200fc020947906b60224319804f179201c4206870e809f02243198041007e51e402481950aba0fbc206819a809b00c48568c86809300c4856804d1ab2162c6b1403f80620124020867300a900c6027803f011200540308057009a0b3c02c81091aae01440184059809e005402b8061007e022416780610f26022431982e9183d015e003804f007e010400c8091016211b40d5805f080e048a027c041009e00fc0b38041002a01a42c8840d165900fe020803f002a0184003879300a2048c0d58057033e2cb42c8863080af1bac3b085550526039c2e7830b073901462068040807f01040278041081a005403087930dd6010409181ab094200fa027c021169501260bd808900922c34077804d190648944fc40498082012408e8056809b0084020404982f6321a020d0ad0d4e01046408c87161a1b0c00c8015190a01843c983b500062a32020c183005a354400a806101120b3c090403f804230aa019c01f00bd00c600085450b1a3042017c2771a2a445c68e4023805e194c32b8031006617fc0e380410f3e00fc0d780228067013c1668f29006600c401f85ff0cae17f4329804d00b23afc732805103ee0bbc11d850b0092280a02cc2cd009d01360268393005d01467458f290bb217542fe8f0f0aa603ea027c601009e0404329803f0cae014412180330bfe17f40714051809e128c017404f9ef200c2026c02f006204b40198031005e00fc2ff86570bfa1804329806d0e62090c21d80e101c5012601f8eeb05fa3afa019c001100a00c432a86570c9a194c070800103d100c6018802f025206fa018c02f0c0206fc06b8102805f00bc02486550bb6102401880cd08a900c6329803f0092104c32685bd044200ca017c033293200bc03e8049006600fc32686530b7a10541338078805f00cc0b6804d0bb2175402c85530caa17fc2fe85db00c6168c0178dbf1b5601940558033099600fc32b86531b4e08ec028402f80d601f40198049082a01e41228409012a104c0b6805906ee00fc2ff86570bfa1804329804f057a03a4017808f010a42ec4d389a5135e11a475f402f805e00c40838e04815746a43af911480d70124026839680cb14cc06f4063807e193432985bc80b30124209841500660fb401f86550c9a194c0b8946108ad01462ff85fd05de479c055404d88be00ca024c04900c6016420680508093012402f804d00b1018e024803300be01641c08062809b0e2c0264063859a18042fe847508be385c0958ed080b3012408a82cd1b4604ac6da40499b8a00cc22f804880a3017c2ff8601069e0162024cf0f00be0e0c79440338baa176c2328033021a0124206805f0bfe18041a7805080930434019805f0092014607a80ea8093) (ReplayFast.packedGroup 6 0xa420180308037005c2a5842702e20dbc06b872508260e5c2018721089e0c0c0134017a15a03ac0018765003e033c00080e900ba005c03e863300d21b44026401781d2000427b8765019e0054021855d0619004e0038091006a010c04a80ef0025000e8568003005a006c00b801d069a1bcc1d980f4805b0ae46cb811101e9000e02a864f0d62015400186490c36109c0658055009200a408c802c80930154264800300923bf40498dac8093000c07480550992000c0678001005218dc2548049006a17c436880688093498403a8637009200e411280b280eb033c09e8fa90ae201d202ac8a700aa1dec1d281ce80ab044445381cf2276015405f805d0006000421380e522ca03c2022c0f7008901f6033819500f900ae2fd802b0eed020602e924080f303dc021400b811e01e40da800a80e73e241728f5280d317dc0d0405f806e00cc3e8801480b702ac056806b0c660262007d0ad001d015e0128057015601cc01a805d0042010c0008633010219e4237801480af103403940518702017a027c56300bd00ee2b4805e80631204271402d890244f2014c4c1006100268568008804f397c2714025812a00a42cd800701de03ac02e80250062015c01280310c7601a493080430c6602143d186fd09a6184428f87b5000213e404b82e10b3600b401d842f004e01442e2860d27fe02440fe804f09c25402028c09700860b84042863300d2498428f87b509a21d0400091030d560a2c0488003011e061c274873b00aa021c02f4027812e010c170803b0052166c0348001010a170c2e8910305aa4ffc265813303fa15f47099191015603740139295078d009604280430c6601a493084d30bae025c1708025005a108c04d4025807600a42d1806924c20004012808f083a016c02885c90155016e2ef805f1e3615a400a4029812e01a4930804300b602541708633010a01743d186890052230a02dc007012e01a49308001008618cc042809505c2017428f87a31d521a243da86fd073219bc2e284cb00b60b52043c11125a20244265860d09d90216003858b000201a601080fc80bb01a402e811b096200c2034c06900ba03fc04281b7010e12ec03c408781a2035402e85a100af00ec02b4085810a12ec02280c7011e053c35f408589760182034c4bb0015017604280bb016e01740038429110a039c03486410a72036413680eb073216043ba90f52426037a042c001016e017406c80e301be1d9402f85690dbe001a034c4b700d101be0c1807080cb080c0034047864e017a015c287050a011a007c02b001d018e05581bd0159016e099951e80b30eec1cc83a1006209b40324027800203ec0438026805f00bc264808300c20564022402f80d602c40ac8048800f001c01780250109001e0458007081a0402003c08b00de027c08084bd011602fc0108001010219e42378006805f022c080805b098e00bc04582e100c600c4044854700b102160428183011504060c1808481ff0084000406380b60224017808b05c204f402c84c68003000403140c38002030a015c001005503f600092c280eb000403a40f3800203ca03dc00100f501560008054818b000406240fb80024a2a014c0010051029e00080a681eb00040e840ef800203fa076c001269d03ae000814481d3000417740e580021362071c0010a2d0386000850681bf000499840dd8002542206cc0011151035600083b681a7000407640d18002079a067c00102810336000843a819300041b640c78002504a05fc001275d02f60009372817700049a640b7800213aa059c00117f102c60008bb2815b000455840ab80022cda04fc0011a35025e0008b16812b0004581409180022bc2047c0011689022e0008ca0811300046a24085800235da041c001178101f60008a5880f3000455d407780022b1a038c001152901be0008ad880db000456e406b8002347a034c0011af5019e0008be680c300046a4405b80023132024c0011835011e0008b7e808b0004612404380022db201cc00113e100de0008a22806b00045374033800226ba017c0011b19005600089c6801f0004501400d80022772005c0011459001e52a8001800e003c00a800d00160004016802f03061ff408b8134805f131c2c780688003001c007800d0016057c000800f02421b0c0214001800e003c006800b002a01843c986eb000212840d5831b00be51c402180c68017005403087930dd617d4005849514da01ac03740278032060c022400d802a01843c9800f000e17d4017800d0356009c248806101a21e4a017c01500c21e4c2fa802f189e147a017c007001e005403087930dd6017487680e7096e011a007c021000f00bc003800f00660052017c007005e003c0008545155e132401a9361001e2abc0ed8001243a1e4c3758299081a0f7a01ac18306cd001e0178007096e12c40188035000248743c986eb005e003c08d805a806b046c6b7403380c21e54003866d0bea0604268402f800200dc01a800f005e12ec2a28033082600e2017c001000e34f490e8545005e2cfa01cc00100ba001c1504037801e00dc00387490b1e037201bc40d155d00be0038ab703620062007c001005e001c01c8d3d0066104c0074033800e017c0568b62801f001c6b78037001e11cc019400f800e000401b8d6f0cda1b541b98765001d00de0038788801f)) (q (ReplayFast.packedGroup 4 0x109c877935301ce0c8c0468014802342b400280010026003c01d8011081a0312007c00f215a01740028001226a0c8c032400fa15a001400980110002017402d8047215a00140328000800b00146d6834d0b2e4c040028d97002642b4453802901ea003c28e80170c2e519400d81710061006e00980051b2e165c98088a70052003c3248427000611941788040802f004c0028d970b2e4c041a688a70052000c85690ed01ea003c324810b021e005c00d876d087a16cc382401b8052533c327859726021df4075851d014a06ac31b8323087202a405186152822017c138804f0186196c003802f018201cc02c8051212d005e01190db0061003e9cf92c70efa1404085923721b6043c0184005a15a001401080f4800b006c00b877b067603e400990ad00060b0c00280a9015e028c30a912b05020f143f6800e800b00840af80130832000c009815f215a0b0c002801b002e1dec19d804b084e0274050912d008244ac03f8052800b0bcc002401b8036000c17880d7069a140a00dc77b002f004c00184270cb2113c00b828901b6178428084fd05e21d740d1401781ae113c32c80030096107c1788c46802742b400184270eca007c00b855f068236bca4180b928fa070407384f5035603ac05e80bf0056004a00bc0170a9605c400d8d97114e) (q (ReplayFast.packedGroup 3 0x84000800b000a017400180cf0022004c079808300ce029c19586330366173c21a401380ba0a1400a803f00da01840068012802b017403880c90032004e0de81b2802302c4035806304f5003e00580b5000a000c142800f01c2032400682e3101201ea007c00501da004c02e86332746163c003400b800a003c008805d004202fc00580070b1e004e0378076801717ec001852121ae17c432185d10356002c08984488023017407480bf01a617c2007c00302220332006c07900c1001602b80968007004485680050002004c007803b017e000c01b804700bd000e8568013001e000c0028007000200ec00680110066) (ReplayFast.packedGroup 2 0x215a000c0008097000e02cc0648080800300140c180bf23ca00942cd805d000e0004040803d0019000605f805d000e011409084d1004243d40008299037600e2003c0090002162c0034009800a008407a811100110016007840d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35179 : (runProg 6 (evenMask 217) (s35179,get4 s35179 0) p35179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h64 h75 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u80 := (R u16 Z758 16)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s35179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4272 u90 90),(R Z7129 u28 28),(R u1 Z3 1)⟩,⟨Z1041,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1041,Z1041⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5524 u93 93),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6106,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4528,(R Z7740 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5224 u93 93),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2295,(R Z5625 u96 96),Z2295,Z2295⟩,⟨Z3327,Z6420,Z3327,Z3327⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4767 u84 84) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1659,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z5730,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z6618,Z3593,Z3593⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4867 u127 127),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1827,(R (R Z5430 u93 93) u127 127),Z1827,Z1827⟩,⟨Z2740,(R Z5856 u127 127),Z2740,Z2740⟩,⟨Z3823,(R (R Z6846 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4371 u93 93) u96 96),(R Z7355 u28 28),(R u65 Z29 65)⟩,⟨Z1089,(R (R Z5144 u84 84) u117 117),Z1089,Z1089⟩,⟨(R u57 Z2100 57),(R Z5544 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3092 u64 64),Z6160,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4621,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5254 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2344,(R (R Z5648 u96 96) u117 117),Z2344,Z2344⟩,⟨Z3385,Z6460,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z559 16),(R Z4794 u90 90),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1706,(R Z5357 u90 90),Z1706,Z1706⟩,⟨(R Z2608 u116 116),Z5761,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3644,(R Z6666 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5060 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5449,Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z5956,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,(R Z6897 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4420 u93 93) u127 127),Z7516,(R u65 Z64 65)⟩,⟨Z1127,(R (R Z5174 u84 84) u117 117),Z1127,Z1127⟩,⟨Z2151,(R (R Z5573 u93 93) u117 117),Z2151,Z2151⟩,⟨(R u62 Z3191 62),Z6284,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4675,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5291 u127 127),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2380 126),(R Z5671 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R Z6520 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z625,(R Z4820 u93 93),Z625,Z625⟩,⟨Z1752,(R Z5377 u90 90),Z1752,Z1752⟩,⟨Z2652,Z5781,Z2652,Z2652⟩,⟨Z3710,Z6724,Z3710,Z3710⟩⟩,⟨⟨Z897,(R (R Z5081 u84 84) u90 90),Z897,Z897⟩,⟨Z1943,Z5471,Z1943,Z1943⟩,⟨(R u57 Z2939 57),Z6004,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3999 u96 96),(R Z6957 u116 116),(R Z3999 u96 96),(R Z3999 u96 96)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4465 u96 96) u127 127),(R Z7596 u28 28),Z164⟩,⟨(R u71 Z1165 71),(R Z5196 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z5596 u96 96),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3228,Z6378,Z3228,Z3228⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4719 u117 117) u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1557,(R (R Z5314 u90 90) u96 96),Z1557,Z1557⟩,⟨(R u107 Z2440 107),Z5700,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3546,(R Z6568 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4843,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1789 u43 43),(R Z5406 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2675,(R Z5831 u127 127),Z2675,Z2675⟩,⟨Z3776,Z6805,Z3776,Z3776⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5102 u84 84) u93 93) u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z5501,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6056,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4160 u84 84),(R Z7058 u28 28),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4292 u90 90),(R Z7141 u108 108),(R u1 Z7 1)⟩,⟨Z1049,(R Z5128 u84 84),Z1049,Z1049⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5528 u93 93) u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3022 57),Z6124,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z292,(R Z4539 u117 117),(R Z7747 u28 28),Z292⟩,⟨(R u57 Z1245 57),(R Z5236 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2306,(R (R Z5631 u96 96) u127 127),Z2306,Z2306⟩,⟨Z3341,Z6428,Z3341,Z3341⟩⟩,⟨⟨(R u75 Z522 75),Z4773,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u1 Z1672 1),(R (R Z5341 u90 90) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5734 u117 117),Z2560,Z2560⟩,⟨Z3609,Z6626,Z3609,Z3609⟩⟩,⟨⟨(R u16 Z783 16),Z4884,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1834,(R Z5435 u96 96),Z1834,Z1834⟩,⟨Z2772,(R (R Z5865 u117 117) u127 127),Z2772,Z2772⟩,⟨Z3833,(R Z6881 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4384 u93 93),(R Z7379 u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨Z1105,(R Z5152 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z5559 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6168,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4632,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u75 Z1370 75),Z5261,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2348,Z5655,Z2348,Z2348⟩,⟨Z3437,(R Z6480 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u75 Z574 75),Z4802,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1726,(R (R Z5362 u90 90) u127 127),Z1726,Z1726⟩,⟨Z2613,Z5766,Z2613,Z2613⟩,⟨Z3651,(R (R Z6694 u108 108) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z859,(R Z5067 u84 84),Z859,Z859⟩,⟨Z1894,Z5454,Z1894,Z1894⟩,⟨(R Z2848 u56 56),Z5976,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3876,Z6918,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4431 u96 96),(R Z7566 u116 116),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R Z5579 u93 93),Z2161,Z2161⟩,⟨(R u126 Z3198 126),Z6350,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4687,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5297 u127 127),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u126 Z2391 126),Z5685,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z6532,Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),(R Z4826 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1756,(R Z5390 u90 90),Z1756,Z1756⟩,⟨Z2658,(R Z5788 u127 127),Z2658,Z2658⟩,⟨Z3726,Z6739,Z3726,Z3726⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1950 u40 40),Z5483,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2943 57),Z6020,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4032,Z6979,Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4471,(R Z7643 u28 28),(R Z189 u67 67)⟩,⟨(R u71 Z1172 71),(R Z5201 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,(R Z5601 u96 96),Z2254,Z2254⟩,⟨(R Z3232 u64 64),(R Z6394 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z441 14),(R (R Z4752 u84 84) u90 90),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1566,(R Z5319 u90 90),Z1566,Z1566⟩,⟨(R u16 Z2461 16),(R Z5707 u127 127),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3563,Z6580,Z3563,Z3563⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4848 u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u107 Z1793 107),(R (R Z5413 u90 90) u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2682,Z5838,Z2682,Z2682⟩,⟨Z3783,Z6809,Z3783,Z3783⟩⟩,⟨⟨Z971,(R (R Z5108 u84 84) u93 93),Z971,Z971⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5509 u93 93) u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2960 121),(R Z6064 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7062,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4308 u90 90),(R Z7172 u116 116),(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5133 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5534 u93 93),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z3046 121),Z6134,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4564,(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z297 u78 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5241 u96 96),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2316,(R Z5636 u96 96),Z2316,Z2316⟩,⟨Z3355,(R Z6442 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z4785 u90 90) u93 93),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u65 Z1689 65),(R (R Z5346 u90 90) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,(R Z5739 u117 117),Z2579,Z2579⟩,⟨Z3615,(R Z6640 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),Z4892,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R (R Z5439 u96 96) u117 117),Z1848,Z1848⟩,⟨(R u62 Z2789 62),Z5890,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,Z6888,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4400 u93 93),Z7490,(R u1 Z38 1)⟩,⟨Z1113,(R Z5165 u84 84),Z1113,Z1113⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5564 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3124,Z6252,Z3124,Z3124⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4648 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5659 u117 117),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3456,Z6492,Z3456,Z3456⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4807,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1739,(R Z5367 u90 90),Z1739,Z1739⟩,⟨Z2622,(R Z5770 u117 117),Z2622,Z2622⟩,⟨Z3668,(R Z6704 u116 116),Z3668,Z3668⟩⟩,⟨⟨Z869,(R (R Z5072 u84 84) u127 127),Z869,Z869⟩,⟨Z1919,(R Z5460 u117 117),Z1919,Z1919⟩,⟨(R u120 Z2858 120),Z5986,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3880,Z6923,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z87,(R Z4443 u96 96),(R Z7586 u116 116),Z87⟩,⟨(R u7 Z1143 7),(R Z5185 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u108 108),(R (R Z5586 u93 93) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3203 126),Z6358,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4695 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1464,(R Z5302 u127 127),Z1464,Z1464⟩,⟨(R Z2423 u43 43),(R Z5689 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,(R Z6542 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z657 14),(R Z4831 u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1760,(R Z5395 u90 90),Z1760,Z1760⟩,⟨(R Z2662 u116 116),Z5821,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,Z6772,Z3737,Z3737⟩⟩,⟨⟨Z926,(R Z5091 u84 84),Z926,Z926⟩,⟨(R u104 Z1962 104),Z5489,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2947 57),Z6030,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4124 u84 84),(R Z6993 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z194,Z4495,(R Z7676 u116 116),Z194⟩,⟨Z1182,(R (R Z5207 u90 90) u127 127),Z1182,Z1182⟩,⟨Z2258,(R (R Z5607 u96 96) u127 127),Z2258,Z2258⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6402,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4757 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5325 u90 90),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u104 Z2488 104),Z5712,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3569,Z6592,Z3569,Z3569⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4853,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u107 Z1805 107),(R Z5419 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2722,(R Z5843 u117 117),Z2722,Z2722⟩,⟨Z3801,Z6822,Z3801,Z3801⟩⟩,⟨⟨Z977,(R (R Z5113 u84 84) u93 93),Z977,Z977⟩,⟨(R u71 Z2016 71),(R (R Z5514 u93 93) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2964 121),Z6076,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4232,(R Z7091 u108 108),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4328,Z7340,(R u65 Z21 65)⟩,⟨Z1079,(R Z5138 u84 84),Z1079,Z1079⟩,⟨(R u104 Z2078 104),(R (R Z5538 u93 93) u117 117),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z3059 121),Z6144,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4575 u117 117),(R (R Z7838 u108 108) u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5248,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2325,(R Z5641 u96 96),Z2325,Z2325⟩,⟨Z3373,Z6450,Z3373,Z3373⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4789 u90 90),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u65 Z1698 65),(R (R (R Z5351 u90 90) u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R Z5746 u127 127),Z2585,Z2585⟩,⟨Z3632,Z6650,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),(R Z4899 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5444,Z1871,Z1871⟩,⟨(R u126 (R u120 Z2812 120) 126),Z5930,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3862,Z6892,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4407 u93 93) u117 117),Z7501,(R u1 Z43 1)⟩,⟨Z1123,(R Z5170 u84 84),Z1123,Z1123⟩,⟨Z2136,(R (R Z5568 u93 93) u117 117),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6264,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4667,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u75 Z1381 75),(R Z5273 u117 117),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u62 Z2365 62),Z5666,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,Z6502,Z3472,Z3472⟩⟩,⟨⟨(R u14 Z605 14),(R Z4815 u93 93),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1744,(R (R Z5372 u90 90) u127 127),Z1744,Z1744⟩,⟨Z2632,(R Z5775 u117 117),Z2632,Z2632⟩,⟨Z3677,Z6713,Z3677,Z3677⟩⟩,⟨⟨Z878,(R (R Z5076 u84 84) u90 90),Z878,Z878⟩,⟨(R Z1923 u117 117),Z5466,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z5996,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3884,(R Z6949 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z141,(R Z4452 u96 96),(R Z7591 u28 28),Z141⟩,⟨(R u7 Z1149 7),(R (R Z5192 u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u108 108),(R Z5591 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3207 126),Z6368,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4707 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R Z5308 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2428 107),(R Z5694 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3530,(R (R Z6556 u28 28) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4837 u96 96) u127 127),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1764,(R (R Z5399 u90 90) u117 117),Z1764,Z1764⟩,⟨Z2668,Z5826,Z2668,Z2668⟩,⟨Z3756,Z6795,Z3756,Z3756⟩⟩,⟨⟨Z943,(R Z5097 u84 84),Z943,Z943⟩,⟨Z1975,(R Z5495 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z6048,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4140 u84 84) u96 96),Z7054,(R (R Z4140 u84 84) u96 96),(R (R Z4140 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4511 u127 127),(R Z7734 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1206 u56 56),Z5215,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2262,(R Z5612 u96 96),Z2262,Z2262⟩,⟨Z3319,(R Z6410 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z470,(R Z4762 u84 84),Z470,Z470⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5330 u90 90) u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z5725,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z6602,Z3575,Z3575⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4862,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1820,(R Z5425 u93 93),Z1820,Z1820⟩,⟨Z2731,(R (R Z5849 u117 117) u127 127),Z2731,Z2731⟩,⟨Z3809,(R Z6837 u116 116),Z3809,Z3809⟩⟩,⟨⟨Z986,(R (R Z5119 u84 84) u96 96),Z986,Z986⟩,⟨(R u71 Z2022 71),(R (R Z5519 u93 93) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6094 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4260 u90 90) u93 93),Z7115,(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4276 u90 90),(R Z7131 u28 28),(R u1 Z4 1)⟩,⟨Z1044,(R (R Z5125 u84 84) u96 96),Z1044,Z1044⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5525 u93 93),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3018,Z6108,Z3018,Z3018⟩⟩,⟨⟨Z247,Z4532,(R Z7742 u28 28),Z247⟩,⟨Z1235,(R Z5227 u93 93),Z1235,Z1235⟩,⟨Z2297,(R Z5626 u96 96),Z2297,Z2297⟩,⟨Z3333,Z6422,Z3333,Z3333⟩⟩,⟨⟨(R Z490 u90 90),(R Z4768 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5338 u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),(R Z5731 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z6620,Z3594,Z3594⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4881,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1828,(R Z5431 u96 96),Z1828,Z1828⟩,⟨Z2741,(R Z5858 u117 117),Z2741,Z2741⟩,⟨Z3824,(R Z6847 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4372 u93 93) u96 96),(R (R Z7358 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),(R Z5146 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2102 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6162 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4624,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5256,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2345,(R (R (R Z5649 u96 96) u117 117) u127 127),Z2345,Z2345⟩,⟨Z3386,Z6464,Z3386,Z3386⟩⟩,⟨⟨Z561,(R Z4797 u90 90),Z561,Z561⟩,⟨Z1712,(R Z5358 u90 90),Z1712,Z1712⟩,⟨(R Z2610 u116 116),Z5762,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3645,(R Z6668 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z853 65),(R Z5062 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R Z5450 u117 117),Z1885,Z1885⟩,⟨Z2825,Z5958,Z2825,Z2825⟩,⟨Z3873,Z6898,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4424 u96 96),(R Z7520 u116 116),(R u65 Z65 65)⟩,⟨Z1128,(R Z5176 u84 84),Z1128,Z1128⟩,⟨Z2154,(R Z5575 u93 93),Z2154,Z2154⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6286 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4676,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5292,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2382 126),Z5680,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z6522,Z3500,Z3500⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4822 u93 93) u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1753,(R (R Z5378 u90 90) u117 117),Z1753,Z1753⟩,⟨Z2655,(R Z5782 u127 127),Z2655,Z2655⟩,⟨Z3713,Z6732,Z3713,Z3713⟩⟩,⟨⟨Z909,(R (R Z5082 u84 84) u90 90),Z909,Z909⟩,⟨(R Z1945 u40 40),(R Z5472 u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2940 57),Z6008,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4004,(R Z6961 u28 28),Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4467 u96 96) u127 127),(R Z7603 u116 116),Z165⟩,⟨(R u71 Z1167 71),(R Z5197 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R (R Z5597 u96 96) u127 127),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3229,Z6380,Z3229,Z3229⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4720 u117 117) u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1560,(R Z5315 u90 90),Z1560,Z1560⟩,⟨(R Z2451 u127 127),(R Z5701 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3547,Z6570,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),Z4844,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),(R (R Z5407 u90 90) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2676,(R Z5833 u117 117),Z2676,Z2676⟩,⟨Z3778,Z6806,Z3778,Z3778⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5103 u84 84) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),(R Z5502 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6058,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4168 u84 84),Z7059,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4295 u90 90),(R Z7148 u108 108),(R u1 Z13 1)⟩,⟨(R Z1070 u93 93),(R Z5130 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z2069 104),(R Z5530 u93 93),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3029 57),Z6126,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4548,(R (R Z7752 u28 28) u116 116),(R Z294 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5237 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,(R Z5632 u96 96),Z2308,Z2308⟩,⟨Z3351,(R Z6434 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4774,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u1 Z1674 1),(R (R Z5342 u90 90) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2561,Z5736,Z2561,Z2561⟩,⟨Z3610,Z6628,Z3610,Z3610⟩⟩,⟨⟨Z811,(R Z4885 u117 117),Z811,Z811⟩,⟨Z1838,(R Z5436 u96 96),Z1838,Z1838⟩,⟨(R u62 Z2777 62),(R Z5868 u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,(R Z6883 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,(R Z4392 u93 93),(R Z7384 u108 108),Z35⟩,⟨Z1107,(R (R Z5153 u84 84) u117 117),Z1107,Z1107⟩,⟨(R u121 Z2117 121),(R Z5560 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u108 108),Z6240,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4635 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,Z5262,Z1372,Z1372⟩,⟨(R u62 Z2351 62),Z5656,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z6484,Z3443,Z3443⟩⟩,⟨⟨(R u75 Z575 75),Z4803,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1729,(R Z5363 u90 90),Z1729,Z1729⟩,⟨Z2617,(R Z5767 u127 127),Z2617,Z2617⟩,⟨Z3656,(R (R Z6696 u108 108) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z864,(R Z5068 u84 84),Z864,Z864⟩,⟨Z1895,Z5456,Z1895,Z1895⟩,⟨(R Z2849 u56 56),Z5978,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3877,Z6919,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4432 u96 96),(R Z7568 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5181 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,(R (R Z5580 u93 93) u127 127),Z2162,Z2162⟩,⟨(R u126 Z3199 126),Z6352,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4688,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5298,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2401,(R Z5686 u127 127),Z2401,Z2401⟩,⟨Z3506,(R Z6534 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4827 u96 96),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1757,(R Z5391 u90 90),Z1757,Z1757⟩,⟨Z2659,Z5817,Z2659,Z2659⟩,⟨Z3729,Z6742,Z3729,Z3729⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5088 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1951 104),Z5486,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2944 57),(R Z6022 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4036 u117 117),(R Z6980 u116 116),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4484,(R Z7644 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5202 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,(R Z5602 u96 96),Z2255,Z2255⟩,⟨(R Z3233 u64 64),(R Z6396 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4754 u84 84) u93 93),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1577,(R Z5320 u90 90),Z1577,Z1577⟩,⟨(R u16 Z2467 16),Z5709,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3564,(R Z6586 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),Z4849,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1794,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1794,Z1794⟩,⟨Z2686,(R Z5839 u117 117),Z2686,Z2686⟩,⟨Z3789,(R Z6816 u116 116),Z3789,Z3789⟩⟩,⟨⟨Z973,(R (R Z5109 u84 84) u93 93),Z973,Z973⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5510 u93 93) u96 96),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2961 121),Z6068,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4184 u84 84),(R Z7064 u108 108),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4312 u90 90) u127 127),(R Z7316 u108 108),(R u1 Z17 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5134 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5535 u93 93),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6136,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4568,(R (R Z7766 u28 28) u116 116),(R Z298 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5243 u96 96) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2318,(R (R Z5637 u96 96) u127 127),Z2318,Z2318⟩,⟨Z3357,(R Z6444 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4786 u90 90) u96 96),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u65 Z1692 65),(R (R Z5347 u90 90) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z5741,Z2581,Z2581⟩,⟨Z3616,Z6644,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R Z4893 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1851 104),(R Z5441 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 Z2790 62),Z5898,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,Z6889,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4403 u93 93),(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨Z1114,(R Z5166 u84 84),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5565 u93 93) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6256 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z334,Z4655,Z334,Z334⟩,⟨(R u75 Z1377 75),(R Z5267 u127 127),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u62 Z2360 62),Z5661,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,(R Z6494 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z599,(R Z4809 u117 117),Z599,Z599⟩,⟨Z1740,(R Z5368 u90 90),Z1740,Z1740⟩,⟨Z2623,Z5772,Z2623,Z2623⟩,⟨Z3672,Z6708,Z3672,Z3672⟩⟩,⟨⟨Z873,(R (R Z5073 u84 84) u90 90),Z873,Z873⟩,⟨(R Z1920 u117 117),Z5462,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z5988,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3881,Z6925,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4444 u96 96),(R Z7588 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u108 108),(R Z5587 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3204 126),Z6360,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4696 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1469 u30 30),(R Z5303 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2425,Z5691,Z2425,Z2425⟩,⟨Z3522,(R Z6544 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u14 Z661 14),(R Z4832 u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1761,(R (R Z5396 u90 90) u127 127),Z1761,Z1761⟩,⟨(R Z2663 u116 116),(R Z5822 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,(R Z6777 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z938,(R Z5092 u84 84),Z938,Z938⟩,⟨(R u104 Z1963 104),(R Z5490 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2948 57),Z6032,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z6994 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4496,(R Z7688 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R Z5208 u93 93),Z1193,Z1193⟩,⟨Z2259,(R Z5609 u96 96),Z2259,Z2259⟩,⟨(R u126 Z3302 126),Z6404,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z456,(R Z4758 u84 84),Z456,Z456⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5326 u90 90) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z5713 u117 117),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3570,(R Z6594 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),Z4857,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),(R Z5421 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2723,Z5845,Z2723,Z2723⟩,⟨Z3803,(R Z6829 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z980,(R (R (R Z5114 u84 84) u93 93) u127 127),Z980,Z980⟩,⟨(R u71 Z2018 71),(R (R Z5515 u93 93) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,Z6080,Z2965,Z2965⟩,⟨(R Z4239 u117 117),(R Z7097 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R Z7349 u108 108),(R u65 Z22 65)⟩,⟨Z1080,(R Z5141 u84 84),Z1080,Z1080⟩,⟨Z2083,(R Z5540 u93 93),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6146,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4576 u117 117),(R (R Z7849 u108 108) u116 116),(R u7 Z317 7)⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨Z2334,(R (R Z5642 u96 96) u127 127),Z2334,Z2334⟩,⟨Z3375,Z6452,Z3375,Z3375⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4791 u90 90),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u65 Z1701 65),(R Z5352 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2586,(R Z5748 u117 117),Z2586,Z2586⟩,⟨Z3633,Z6652,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R Z4903 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,Z5446,Z1873,Z1873⟩,⟨(R u126 (R u120 Z2813 120) 126),Z5942,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3863,Z6893,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4408 u93 93) u117 117),Z7506,(R u1 Z45 1)⟩,⟨Z1124,(R (R Z5171 u84 84) u127 127),Z1124,Z1124⟩,⟨Z2140,(R Z5570 u93 93),Z2140,Z2140⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6268,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4668,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u75 Z1384 75),Z5275,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5667,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3488,Z6508,Z3488,Z3488⟩⟩,⟨⟨(R u14 Z606 14),(R Z4816 u93 93),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1746,(R Z5374 u90 90),Z1746,Z1746⟩,⟨Z2633,Z5777,Z2633,Z2633⟩,⟨Z3706,Z6715,Z3706,Z3706⟩⟩,⟨⟨Z879,(R (R Z5077 u84 84) u90 90),Z879,Z879⟩,⟨Z1924,Z5467,Z1924,Z1924⟩,⟨(R u120 (R u104 Z2924 104) 120),Z5998,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3885,Z6950,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4456 u96 96) u117 117),(R (R Z7593 u28 28) u108 108),Z161⟩,⟨(R u71 Z1158 71),(R Z5193 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z5592 u96 96),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3208 126),Z6370,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4708 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R Z5309 u117 117) u127 127),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R u107 Z2432 107),Z5696,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,(R Z6560 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z705,Z4838,Z705,Z705⟩,⟨Z1765,(R Z5401 u90 90),Z1765,Z1765⟩,⟨Z2669,(R Z5827 u127 127),Z2669,Z2669⟩,⟨Z3762,(R Z6796 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z958,(R (R Z5098 u84 84) u117 117),Z958,Z958⟩,⟨Z1977,Z5497,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6050,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4144 u84 84),Z7055,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4512 u127 127),(R Z7735 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),Z5216,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2264 u43 43),(R (R Z5613 u96 96) u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3321,(R Z6412 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z481,(R Z4763 u84 84),Z481,Z481⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5332 u90 90) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z5726,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z6604,Z3579,Z3579⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4863,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1821,(R Z5426 u93 93),Z1821,Z1821⟩,⟨Z2732,(R Z5852 u127 127),Z2732,Z2732⟩,⟨Z3818,(R Z6839 u28 28),Z3818,Z3818⟩⟩,⟨⟨Z989,(R (R Z5120 u84 84) u96 96),Z989,Z989⟩,⟨(R u71 Z2023 71),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6096 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4263 u90 90) u96 96),(R Z7118 u28 28),(R (R Z4263 u90 90) u96 96),(R (R Z4263 u90 90) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4284 u90 90),(R (R Z7133 u28 28) u108 108),(R u1 Z5 1)⟩,⟨Z1046,(R (R (R Z5126 u84 84) u96 96) u127 127),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5526 u93 93),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z3019 57),Z6114,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u14 Z267 14),Z4535,(R (R Z7744 u28 28) u108 108),(R u14 Z267 14)⟩,⟨(R u57 Z1239 57),(R Z5228 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,(R (R Z5628 u96 96) u117 117),Z2299,Z2299⟩,⟨Z3337,Z6424,Z3337,Z3337⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4771 u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1666 1),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z5732,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,(R Z6622 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u16 Z775 16),(R Z4882 u127 127),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1832,(R Z5432 u96 96),Z1832,Z1832⟩,⟨Z2744,(R (R Z5859 u117 117) u127 127),Z2744,Z2744⟩,⟨Z3825,(R Z6854 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4376 u93 93),(R (R Z7360 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R Z1102 u30 30),(R Z5150 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2105 u43 43),(R Z5549 u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6164 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4628,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5257 u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2346,(R (R Z5652 u96 96) u127 127),Z2346,Z2346⟩,⟨Z3388,Z6468,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z564 16),(R (R Z4798 u90 90) u127 127),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1723,(R (R Z5359 u90 90) u117 117),Z1723,Z1723⟩,⟨Z2611,Z5763,Z2611,Z2611⟩,⟨Z3647,Z6670,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z854 65),(R Z5063 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z5452,Z1888,Z1888⟩,⟨Z2836,Z5968,Z2836,Z2836⟩,⟨Z3874,(R Z6899 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4428 u96 96),(R Z7522 u28 28),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5177 u84 84) u127 127),Z1129,Z1129⟩,⟨Z2157,(R (R Z5576 u93 93) u127 127),Z2157,Z2157⟩,⟨(R u126 Z3195 126),(R Z6288 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4679 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5294 u117 117),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u126 Z2386 126),Z5681,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,Z6524,Z3501,Z3501⟩⟩,⟨⟨(R Z647 u78 78),(R Z4824 u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1754,(R Z5380 u90 90),Z1754,Z1754⟩,⟨Z2656,(R Z5784 u117 117),Z2656,Z2656⟩,⟨Z3715,Z6735,Z3715,Z3715⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),Z5481,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2941 57),(R Z6014 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4012,(R Z6972 u28 28),Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4468 u96 96) u127 127),(R Z7632 u116 116),Z166⟩,⟨(R u71 Z1169 71),(R Z5198 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5598 u96 96),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3230,(R Z6386 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z431 65),(R Z4732 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,(R Z5316 u90 90),Z1563,Z1563⟩,⟨Z2454,(R Z5703 u117 117),Z2454,Z2454⟩,⟨Z3548,Z6572,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z720 7),(R Z4845 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),(R Z5410 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2680,(R (R Z5834 u117 117) u127 127),Z2680,Z2680⟩,⟨Z3780,Z6807,Z3780,Z3780⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5105 u84 84) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),Z6060,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4171 u84 84),Z7060,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4300 u90 90) u117 117),(R Z7154 u108 108),(R u1 Z14 1)⟩,⟨(R Z1072 u117 117),(R Z5131 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5531 u93 93) u127 127),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3031 57),(R Z6130 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4552 u127 127),(R Z7753 u28 28),(R Z295 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5239 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z5633 u96 96),Z2310,Z2310⟩,⟨Z3352,(R Z6436 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u75 Z525 75),Z4777,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u1 Z1677 1),(R (R Z5344 u90 90) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2573,(R Z5737 u127 127),Z2573,Z2573⟩,⟨Z3613,Z6632,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),Z4887,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u40 40),(R Z5437 u96 96),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 Z2780 62),(R (R Z5871 u117 117) u127 127),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3837,Z6885,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4396 u93 93),Z7385,(R u1 Z36 1)⟩,⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z5561 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6244,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4636 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1373 75),Z5263,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u62 Z2354 62),Z5657,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,(R Z6486 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u75 Z580 75),Z4805,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1734,(R Z5365 u90 90),Z1734,Z1734⟩,⟨Z2619,Z5768,Z2619,Z2619⟩,⟨Z3661,(R Z6700 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z866,(R (R Z5069 u84 84) u117 117),Z866,Z866⟩,⟨Z1897,Z5457,Z1897,Z1897⟩,⟨(R Z2850 u56 56),Z5980,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3878,Z6920,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4437 u96 96),(R Z7578 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,(R (R Z5582 u93 93) u117 117),Z2171,Z2171⟩,⟨(R u126 Z3200 126),Z6354,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,(R Z4691 u127 127),Z387,Z387⟩,⟨Z1459,(R Z5299 u117 117),Z1459,Z1459⟩,⟨Z2404,Z5687,Z2404,Z2404⟩,⟨Z3517,(R Z6536 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4828 u96 96),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1758,(R Z5392 u90 90),Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z5818,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,(R Z6744 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5089 u84 84) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1954 104),(R Z5487 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2945 57),(R Z6024 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4044,(R Z6990 u116 116),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4488,(R Z7645 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R (R Z5604 u96 96) u117 117),Z2256,Z2256⟩,⟨(R Z3234 u64 64),Z6398,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4755 u84 84) u96 96),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1578,(R Z5321 u90 90),Z1578,Z1578⟩,⟨(R (R Z2475 u40 40) u64 64),Z5710,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3566,(R Z6588 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),Z4851,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R (R Z5417 u90 90) u127 127),Z1797,Z1797⟩,⟨(R Z2689 u56 56),Z5841,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3799,Z6817,Z3799,Z3799⟩⟩,⟨⟨Z974,(R (R Z5110 u84 84) u93 93),Z974,Z974⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5511 u93 93) u96 96),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2962 121),Z6070,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4188 u84 84) u127 127),Z7067,(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4316 u93 93),(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨Z1076,(R Z5136 u84 84),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5536 u93 93),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z3048 121),Z6138,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4571,(R (R Z7768 u28 28) u116 116),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5245 u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2319,(R Z5638 u96 96),Z2319,Z2319⟩,⟨Z3359,Z6446,Z3359,Z3359⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R Z4787 u90 90),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R u65 Z1694 65),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,(R Z5742 u127 127),Z2582,Z2582⟩,⟨Z3619,(R Z6646 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z830 1),Z4896,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1857 104),(R (R Z5442 u96 96) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2792 62),Z5910,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,Z6890,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4404 u93 93),(R Z7499 u116 116),(R u1 Z41 1)⟩,⟨Z1116,(R Z5167 u84 84),Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R Z5566 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6260,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4659 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z5270,Z1378,Z1378⟩,⟨(R u62 Z2362 62),(R Z5662 u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3469,(R Z6496 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u14 Z602 14),(R Z4812 u127 127),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1741,(R (R Z5369 u90 90) u117 117),Z1741,Z1741⟩,⟨Z2626,(R Z5773 u127 127),Z2626,Z2626⟩,⟨Z3674,(R Z6710 u116 116),Z3674,Z3674⟩⟩,⟨⟨Z875,(R (R (R Z5074 u84 84) u90 90) u93 93),Z875,Z875⟩,⟨(R Z1921 u117 117),(R Z5463 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z5990 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3882,Z6926,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4447 u96 96),(R Z7589 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u108 108),(R Z5588 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3205 126),(R Z6362 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4703,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1470 u30 30),Z5305,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2426 u43 43),(R Z5692 u127 127),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3524,(R Z6548 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z4834 u96 96) u117 117),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1762,(R Z5397 u90 90),Z1762,Z1762⟩,⟨(R Z2664 u116 116),Z5823,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3741,Z6793,Z3741,Z3741⟩⟩,⟨⟨Z940,(R Z5095 u84 84),Z940,Z940⟩,⟨(R u104 Z1965 104),Z5492,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2949 121),Z6040,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4136 u84 84) u93 93),(R (R Z6997 u28 28) u108 108),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4500 u117 117),(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z5210,Z1203,Z1203⟩,⟨Z2260,(R Z5610 u96 96),Z2260,Z2260⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6406,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z457 14),(R Z4760 u84 84),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z5327 u90 90) u93 93) u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2507,Z5715,Z2507,Z2507⟩,⟨Z3572,(R Z6596 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4860,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R Z1814 u67 67),(R Z5423 u93 93),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2726,(R Z5846 u127 127),Z2726,Z2726⟩,⟨Z3805,Z6830,Z3805,Z3805⟩⟩,⟨⟨Z982,(R (R Z5115 u84 84) u96 96),Z982,Z982⟩,⟨(R u71 Z2019 71),(R (R Z5516 u93 93) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6086 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4248,(R Z7108 u28 28),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4368 u127 127),(R Z7353 u28 28),(R u65 Z23 65)⟩,⟨Z1082,(R Z5142 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R (R Z5541 u93 93) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z6154 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),Z4584,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1352,Z5252,Z1352,Z1352⟩,⟨Z2336,(R Z5645 u96 96),Z2336,Z2336⟩,⟨Z3382,(R Z6454 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z4792 u90 90),Z546,Z546⟩,⟨(R u65 Z1703 65),(R Z5353 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R (R Z5749 u117 117) u127 127),Z2596,Z2596⟩,⟨Z3641,(R Z6660 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5057 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,Z5447,Z1876,Z1876⟩,⟨(R u126 Z2815 126),Z5950,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3864,Z6894,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4415 u93 93),(R Z7510 u116 116),(R u65 Z62 65)⟩,⟨Z1125,(R Z5172 u84 84),Z1125,Z1125⟩,⟨Z2147,(R (R Z5571 u93 93) u127 127),Z2147,Z2147⟩,⟨(R u62 Z3181 62),Z6272,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4671 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z5287,Z1389,Z1389⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5668 u117 117),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3489,Z6512,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z609 14),(R Z4818 u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1749,(R Z5375 u90 90),Z1749,Z1749⟩,⟨Z2635,(R Z5778 u127 127),Z2635,Z2635⟩,⟨Z3707,(R Z6721 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z882,(R (R Z5078 u84 84) u90 90),Z882,Z882⟩,⟨Z1931,Z5468,Z1931,Z1931⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6000,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨Z3886,Z6953,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z162,(R Z4463 u96 96),(R Z7594 u28 28),Z162⟩,⟨(R u71 Z1161 71),(R (R Z5194 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z5593 u96 96),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3209 126),Z6374,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4715 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5312 u127 127),Z1553,Z1553⟩,⟨(R u107 Z2434 107),(R Z5697 u127 127),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,(R (R Z6562 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4839,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1787 u43 43),(R (R Z5402 u90 90) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2670,(R Z5828 u117 117),Z2670,Z2670⟩,⟨Z3763,Z6797,Z3763,Z3763⟩⟩,⟨⟨Z961,(R Z5100 u84 84),Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z5498 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6052,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4148 u84 84),Z7056,(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4516,(R (R Z7737 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1212 120),Z5220,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2265 u43 43),(R Z5615 u96 96),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3322,Z6416,Z3322,Z3322⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4764 u84 84) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u16 Z1614 16),(R (R Z5333 u90 90) u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2535 121),Z5727,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z6608,Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4864 u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1822,(R (R Z5427 u93 93) u117 117),Z1822,Z1822⟩,⟨Z2735,(R Z5853 u117 117),Z2735,Z2735⟩,⟨Z3820,(R Z6841 u28 28),Z3820,Z3820⟩⟩,⟨⟨Z1023,(R (R Z5121 u84 84) u96 96),Z1023,Z1023⟩,⟨(R u104 Z2057 104),(R Z5521 u93 93),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6098,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4264 u90 90) u96 96),(R Z7124 u108 108),(R (R Z4264 u90 90) u96 96),(R (R Z4264 u90 90) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4288 u90 90),(R (R Z7135 u28 28) u116 116),(R u1 Z6 1)⟩,⟨Z1047,(R Z5127 u84 84),Z1047,Z1047⟩,⟨(R u104 Z2067 104),(R Z5527 u93 93),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3020 57),Z6120,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4536,(R (R Z7746 u28 28) u116 116),Z270⟩,⟨(R u57 Z1242 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2304,(R Z5630 u96 96),Z2304,Z2304⟩,⟨Z3339,Z6426,Z3339,Z3339⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4772,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1668 1),(R (R Z5340 u90 90) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u117 117),Z5733,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R Z6624 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u16 Z777 16),Z4883,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1833,(R Z5433 u96 96),Z1833,Z1833⟩,⟨Z2745,(R Z5862 u127 127),Z2745,Z2745⟩,⟨Z3830,(R Z6872 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4380 u93 93),Z7364,(R u65 Z33 65)⟩,⟨Z1103,(R Z5151 u84 84),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5550 u93 93) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6166,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4631,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨Z2347,Z5653,Z2347,Z2347⟩,⟨Z3390,Z6472,Z3390,Z3390⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),Z4801,(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨Z1724,(R Z5361 u90 90),Z1724,Z1724⟩,⟨(R Z2612 u116 116),(R Z5764 u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3649,Z6672,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z856 65),(R Z5066 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5453 u127 127),Z1893,Z1893⟩,⟨Z2839,Z5974,Z2839,Z2839⟩,⟨Z3875,Z6900,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4429 u96 96),(R (R Z7529 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5178 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,(R (R Z5577 u93 93) u117 117),Z2159,Z2159⟩,⟨(R u126 Z3197 126),Z6292,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4680 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5296,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z5682,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,(R Z6528 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4825 u93 93) u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1755,(R (R Z5381 u90 90) u127 127),Z1755,Z1755⟩,⟨Z2657,(R (R Z5785 u117 117) u127 127),Z2657,Z2657⟩,⟨Z3725,(R Z6738 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1949,Z5482,Z1949,Z1949⟩,⟨(R u57 Z2942 57),(R Z6016 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4024,Z6976,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4469,(R Z7641 u116 116),(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z1171 71),(R Z5200 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,(R Z5600 u96 96),Z2253,Z2253⟩,⟨Z3231,Z6392,Z3231,Z3231⟩⟩,⟨⟨Z440,(R Z4751 u84 84),Z440,Z440⟩,⟨Z1564,(R Z5317 u90 90),Z1564,Z1564⟩,⟨(R u16 Z2458 16),(R (R Z5704 u117 117) u127 127),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3550,Z6576,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),Z4847,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1792,(R (R Z5411 u90 90) u127 127),Z1792,Z1792⟩,⟨Z2681,(R Z5837 u127 127),Z2681,Z2681⟩,⟨Z3782,(R Z6808 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5107 u84 84) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1997 7),(R Z5508 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),(R Z6062 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4172 u84 84),Z7061,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4307 u90 90),(R Z7159 u108 108),(R u1 Z15 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5132 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z2071 104),(R Z5532 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3033 57),(R Z6131 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z296,Z4560,(R (R Z7757 u28 28) u116 116),Z296⟩,⟨(R u121 Z1277 121),(R Z5240 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,(R (R Z5634 u96 96) u117 117),Z2313,Z2313⟩,⟨Z3353,Z6440,Z3353,Z3353⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4782,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u1 Z1678 1),(R (R Z5345 u90 90) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2576,Z5738,Z2576,Z2576⟩,⟨Z3614,(R Z6638 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R Z4888 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1845 104),(R Z5438 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 Z2781 62),Z5878,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,Z6887,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4399 u93 93),(R (R Z7393 u108 108) u116 116),(R u1 Z37 1)⟩,⟨Z1110,(R (R Z5156 u84 84) u127 127),Z1110,Z1110⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5562 u93 93) u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6248,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u75 Z1375 75),(R Z5264 u117 117),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u62 Z2356 62),Z5658,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,(R Z6488 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z586,Z4806,Z586,Z586⟩,⟨Z1735,(R Z5366 u90 90),Z1735,Z1735⟩,⟨Z2620,Z5769,Z2620,Z2620⟩,⟨Z3663,(R Z6702 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z868,(R Z5071 u84 84),Z868,Z868⟩,⟨Z1902,Z5458,Z1902,Z1902⟩,⟨(R u120 Z2857 120),Z5984,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3879,(R Z6922 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4441 u96 96),Z7579,(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2180,Z2180⟩,⟨(R u126 Z3202 126),Z6356,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4692 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨Z2417,Z5688,Z2417,Z2417⟩,⟨Z3519,(R Z6538 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z4830 u96 96),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1759,(R (R Z5393 u90 90) u117 117),Z1759,Z1759⟩,⟨(R Z2661 u116 116),(R Z5819 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,Z6765,Z3735,Z3735⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5090 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,Z5488,Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z6028,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4047 u127 127),(R Z6992 u28 28),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4492,(R (R Z7650 u28 28) u116 116),(R (R Z192 u67 67) u84 84)⟩,⟨Z1177,(R Z5206 u90 90),Z1177,Z1177⟩,⟨Z2257,(R Z5606 u96 96),Z2257,Z2257⟩,⟨(R Z3235 u64 64),Z6400,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4756 u84 84),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1579,(R Z5322 u90 90),Z1579,Z1579⟩,⟨(R u104 Z2482 104),Z5711,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3568,Z6590,Z3568,Z3568⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z4852,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u107 Z1799 107),(R (R Z5418 u93 93) u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2692 u56 56),(R Z5842 u127 127),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3800,(R Z6819 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z976,(R (R (R Z5111 u84 84) u93 93) u117 117),Z976,Z976⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5513 u93 93) u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2963 121),Z6072,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4200 u93 93),(R Z7085 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4320 u96 96),(R Z7339 u108 108),(R u65 Z20 65)⟩,⟨Z1077,(R (R Z5137 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5537 u93 93),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6142,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4572,(R Z7821 u116 116),(R u7 Z315 7)⟩,⟨(R Z1312 u28 28),Z5247,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2320,(R (R Z5639 u96 96) u117 117),Z2320,Z2320⟩,⟨Z3372,Z6448,Z3372,Z3372⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z4788 u90 90),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u65 Z1695 65),(R (R Z5350 u90 90) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2584,(R Z5743 u117 117),Z2584,Z2584⟩,⟨Z3620,(R Z6648 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R Z4897 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5443,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5918,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3861,(R Z6891 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4405 u93 93) u117 117),Z7500,(R u1 Z42 1)⟩,⟨Z1119,(R (R Z5168 u84 84) u117 117),Z1119,Z1119⟩,⟨(R u121 Z2128 121),(R Z5567 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6262,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4660 u117 117),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u75 Z1379 75),Z5271,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5665,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3471,Z6500,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4813 u93 93) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1743,(R Z5371 u90 90),Z1743,Z1743⟩,⟨Z2631,Z5774,Z2631,Z2631⟩,⟨Z3675,(R Z6712 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z877,(R (R (R Z5075 u84 84) u90 90) u96 96),Z877,Z877⟩,⟨(R Z1922 u117 117),Z5465,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z5992 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3883,(R Z6928 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4448 u96 96),(R Z7590 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z5590 u96 96),Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z6363 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4704,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1471 u30 30),(R Z5306 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2427 u43 43),Z5693,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3528,(R (R Z6554 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4836 u96 96),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1763,(R Z5398 u90 90),Z1763,Z1763⟩,⟨Z2665,(R Z5824 u117 117),Z2665,Z2665⟩,⟨Z3754,Z6794,Z3754,Z3754⟩⟩,⟨⟨Z942,(R Z5096 u84 84),Z942,Z942⟩,⟨Z1968,(R Z5493 u127 127),Z1968,Z1968⟩,⟨(R u121 Z2950 121),Z6046,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4139 u84 84) u96 96),(R (R Z6999 u28 28) u116 116),(R (R Z4139 u84 84) u96 96),(R (R Z4139 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4508,(R Z7703 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u56 56),Z5211,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2261,(R Z5611 u96 96),Z2261,Z2261⟩,⟨Z3318,Z6408,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z459 14),(R Z4761 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5328 u90 90) u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R Z5716 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z6600,Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4861,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1818,(R Z5424 u93 93),Z1818,Z1818⟩,⟨Z2729,(R Z5848 u117 117),Z2729,Z2729⟩,⟨Z3806,Z6832,Z3806,Z3806⟩⟩,⟨⟨Z983,(R (R Z5117 u84 84) u96 96),Z983,Z983⟩,⟨(R u71 Z2021 71),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6092,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7114 u108 108),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4369 u93 93) u96 96),(R Z7354 u28 28),(R u65 Z28 65)⟩,⟨Z1088,(R Z5143 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R Z5543 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3079,Z6158,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z320 71),(R Z4587 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨Z2342,(R (R Z5646 u96 96) u127 127),Z2342,Z2342⟩,⟨Z3384,(R Z6456 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z557 16),(R Z4793 u90 90),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1704 65),(R Z5356 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),(R Z5752 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3642,Z6664,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),(R Z5058 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1877,Z5448,Z1877,Z1877⟩,⟨(R u126 Z2816 126),Z5954,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,Z6895,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4416 u93 93),(R Z7512 u28 28),(R u65 Z63 65)⟩,⟨Z1126,(R Z5173 u84 84),Z1126,Z1126⟩,⟨Z2149,(R Z5572 u93 93),Z2149,Z2149⟩,⟨(R u62 Z3182 62),(R Z6280 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4672 u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1430,(R Z5288 u117 117),Z1430,Z1430⟩,⟨(R u126 Z2377 126),Z5670,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3491,(R Z6518 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z615,(R Z4819 u93 93),Z615,Z615⟩,⟨Z1750,(R Z5376 u90 90),Z1750,Z1750⟩,⟨Z2651,(R Z5779 u117 117),Z2651,Z2651⟩,⟨Z3708,Z6722,Z3708,Z3708⟩⟩,⟨⟨Z887,(R (R Z5080 u84 84) u90 90),Z887,Z887⟩,⟨Z1934,(R Z5469 u117 117),Z1934,Z1934⟩,⟨(R u57 Z2938 57),Z6002,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3988 u90 90),(R Z6955 u108 108),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R Z4464 u96 96),(R (R Z7595 u28 28) u116 116),Z163⟩,⟨(R u71 Z1163 71),(R (R Z5195 u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R (R Z5594 u96 96) u117 117),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3210 126),Z6376,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4716 u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1554,(R (R Z5313 u90 90) u93 93),Z1554,Z1554⟩,⟨(R u107 Z2438 107),(R Z5698 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,(R (R Z6564 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4842,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1788,(R Z5403 u90 90),Z1788,Z1788⟩,⟨Z2674,Z5830,Z2674,Z2674⟩,⟨Z3775,(R Z6804 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5101 u84 84) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),(R Z5499 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6054,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4152 u84 84),Z7057,(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4524,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),(R (R Z5222 u93 93) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2267 u43 43),(R (R Z5616 u96 96) u127 127),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3326,Z6418,Z3326,Z3326⟩⟩,⟨⟨(R Z488 u78 78),(R Z4766 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5335 u90 90) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z5728 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z6614 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4866,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1826,(R Z5429 u93 93),Z1826,Z1826⟩,⟨Z2738,Z5855,Z2738,Z2738⟩,⟨Z3821,(R (R Z6844 u28 28) u108 108),Z3821,Z3821⟩⟩,⟨⟨Z1032,(R (R Z5122 u84 84) u96 96),Z1032,Z1032⟩,⟨(R u104 Z2058 104),(R Z5522 u93 93),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6100,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4268 u90 90),(R Z7128 u28 28),(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35179 ok35179)
