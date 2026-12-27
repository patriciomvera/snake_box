import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s21866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548388380) (lf 90117) (lf 90117)) (node (lf 10920940892388331929636) (lf 125358016593996) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14295916691) (lf 3522841)) (node (node (lf 81000833945388945089052676) (lf 136347495432232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416606373) (lf 8781397851398063046664) (lf 12416606373) (lf 12416606373)) (lf 122610245066955) (lf 3359063)) (node (node (lf 1745053) (lf 8043735273822407524396) (lf 1745053) (lf 1745053)) (node (lf 14161633475) (lf 882787997316579350) (lf 14161633475) (lf 14161633475)) (lf 16040911015) (lf 327691)) (node (node (lf 14966579355) (lf 13690830906) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 855785095410728998) (lf 120410416455883) (lf 120410416455883)) (lf 8121147479) (lf 475160))) (node (node (node (lf 1335443) (lf 8412634117704157593628) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 9150566962934502342742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 990910679573217476) (lf 3260711)) (node (node (lf 81605370723245044590002182) (lf 14227767336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841239) (lf 882780300735184904) (lf 105015642841239) (lf 105015642841239)) (lf 14832853149) (lf 3424613)) (node (node (lf 117659959222418) (lf 981884780365168694) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747322053) (lf 828753601639006240) (lf 117111747322053) (lf 117111747322053)) (lf 15235375275) (lf 13422362631)) (node (node (lf 10805821584) (lf 954875276826345536) (lf 10805821584) (lf 10805821584)) (node (lf 114912724082885) (lf 7010555475006696325162) (lf 114912724082885) (lf 114912724082885)) (lf 1693419988264583272) (lf 1035944469373550616))) (node (node (node (lf 13221601413) (lf 8486529180390187106332) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 6051162634893771505672) (lf 4228243499) (lf 4228243499)) (lf 9076798002144061571222) (lf 3408183)) (node (node (lf 5435957261) (lf 819749694074175532) (lf 5435957261) (lf 5435957261)) (node (lf 4094124061) (lf 7010528436916257636364) (lf 4094124061) (lf 4094124061)) (lf 6913040483) (lf 3252619)) (node (node (lf 981871590655615114) (lf 9150485880549023481910) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15503909059) (lf 8191237162221244547104) (lf 15503909059) (lf 15503909059)) (lf 16040911055) (lf 85764591550488)) (node (node (lf 55528357437477) (lf 16643981376) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 936856486981271620) (lf 7449862223) (lf 7449862223)) (lf 210014640652382) (lf 918820090991149084))) (node (node (node (lf 109960827576452) (lf 1026920777309929512) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416605737) (lf 720650714149552136) (lf 35737416605737) (lf 35737416605737)) (lf 136903762026697) (lf 3342661)) (node (node (lf 14027202705) (lf 918828887084367916) (lf 14027202705) (lf 14027202705)) (node (lf 105015575691422) (lf 6493992586751244533782) (lf 105015575691422) (lf 105015575691422)) (lf 107598678076773038304280612) (lf 3539325)) (node (node (lf 990879889489084556) (lf 125356540198966) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729796874249) (lf 7010555471708161441828) (lf 57729796874249) (lf 57729796874249)) (lf 811059) (lf 900814488306286616)) (node (node (lf 127005875298467) (lf 136352864600136) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912858317001) (lf 8191327257303536304202) (lf 114912858317001) (lf 114912858317001)) (lf 3195149) (lf 9150359765465805717532)))) (node (node (node (node (lf 548871) (lf 981870486714056732) (lf 548871) (lf 548871)) (node (lf 10994520702001000833034) (lf 9150611993433217990732) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 14698569923) (lf 3293467)) (node (node (lf 112710479093893) (lf 13422362664) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349489316) (lf 7969786148149640167432) (lf 12349489316) (lf 12349489316)) (lf 999920078253801626) (lf 3359067)) (node (node (lf 30238247673875) (lf 117659287601196) (lf 30238247673875) (lf 30238247673875)) (node (lf 55530505183301) (lf 8781623039076013375510) (lf 55530505183301) (lf 55530505183301)) (lf 57731273498697) (lf 981879282806915079)) (node (node (lf 8191210140627843104918) (lf 14362001466) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14698520779) (lf 972878685722574886) (lf 14698520779) (lf 14698520779)) (lf 974903) (lf 524312))) (node (node (node (lf 872488965) (lf 8412670146501176623132) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 9150611998930776129622) (lf 97318390243469) (lf 97318390243469)) (lf 12618104419557713788950) (lf 3522857)) (node (node (lf 1695889) (lf 14362001448) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 972852293282758664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1826911) (lf 3359079)) (node (node (lf 48930482233367) (lf 1116992771199549494) (lf 48930482233367) (lf 48930482233367)) (node (lf 117111478853765) (lf 828759099197227040) (lf 117111478853765) (lf 117111478853765)) (lf 15168258218) (lf 1026932874555457612)) (node (node (lf 3422904355) (lf 1035940071326974016) (lf 3422904355) (lf 3422904355)) (node (lf 121510062301381) (lf 972870984980430890) (lf 121510062301381) (lf 121510062301381)) (lf 140754200477912) (lf 1026940568519524376))) (node (node (node (lf 73735) (lf 954857684640038952) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 6124994647185017716744) (lf 11879702699) (lf 11879702699)) (lf 48934106603545) (lf 3391803)) (node (node (lf 3288604689) (lf 8043600165833586163756) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 7969786150348663422988) (lf 1564735) (lf 1564735)) (lf 15369789635) (lf 3449251)) (node (node (lf 18143888236557) (lf 8412634131997808754742) (lf 18143888236557) (lf 18143888236557)) (node (lf 126458200129730) (lf 999887085186564128) (lf 126458200129730) (lf 126458200129730)) (lf 16040730801) (lf 981870486713761816)) (node (node (lf 125905692565667) (lf 8412634141893413404744) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695947) (lf 999917876880851032) (lf 1695947) (lf 1695947)) (lf 3187075) (lf 1026906483658653724))) (node (node (node (lf 109960827576452) (lf 112155286781992) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702701) (lf 828752500516749320) (lf 11879702701) (lf 11879702701)) (lf 1117012018962530504) (lf 3244363)) (node (node (lf 1269907) (lf 1026915279751872556) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702560) (lf 828753600967917590) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15369781412) (lf 3441023)) (node (node (lf 6375612447) (lf 9150611981338590085174) (lf 6375612447) (lf 6375612447)) (node (lf 14564270277) (lf 101166076461092) (lf 14564270277) (lf 14564270277)) (lf 2023635) (lf 1116987273641295896)) (node (node (lf 126456052375714) (lf 7896161338824648720460) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724066449) (lf 1071975465952804952) (lf 114912724066449) (lf 114912724066449)) (lf 3162383) (lf 7822239228152575868956)))) (node (node (node (node (lf 548899) (lf 1116978477548437532) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 8412697198885266473044) (lf 783720904639398026) (lf 783720904639398026)) (lf 12544308438262711230546) (lf 3178785)) (node (node (lf 7526974222789667537028) (lf 954875276826345512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 936849886690279432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6241869909) (lf 3211615)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926090784102505085681668) (lf 7674701303260138422298) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57731273269289) (lf 900819990360948790)) (node (node (lf 35736342732817) (lf 15301640250) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535388921925) (lf 7231979452087373643814) (lf 44535388921925) (lf 44535388921925)) (lf 16712130775) (lf 954875276826345496))) (node (node (node (lf 4630618117) (lf 9150548916650155622428) (lf 4630618117) (lf 4630618117)) (node (lf 95119165653132) (lf 8486529214475047567450) (lf 95119165653132) (lf 95119165653132)) (lf 16577667287) (lf 3326251)) (node (node (lf 1433759) (lf 1026940568519524392) (lf 1433759) (lf 1433759)) (node (lf 16644513974) (lf 6051207673089068548108) (lf 16644513974) (lf 16644513974)) (lf 12913148743045081579550) (lf 3539303)) (node (node (lf 1269787) (lf 963870381587300406) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 909828290536620064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 14630871130)) (node (node (lf 15235063971) (lf 1026937269984591936) (lf 15235063971) (lf 15235063971)) (node (lf 990906280989769868) (lf 855780693203468336) (lf 990906280989769868) (lf 990906280989769868)) (lf 958573) (lf 15435874328))) (node (node (node (lf 40134926082057) (lf 1026915279751708712) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452199) (lf 675614717875765256) (lf 11745452199) (lf 11745452199)) (lf 66526426865737) (lf 3350935)) (node (node (lf 10805715085) (lf 900814488306401324) (lf 10805715085) (lf 10805715085)) (node (lf 4362592311) (lf 6051252714582900473878) (lf 4362592311) (lf 4362592311)) (lf 15504007331) (lf 3187075)) (node (node (lf 10478164998020239958042) (lf 9150539923744552026166) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 48933703852101) (lf 7969741127546529169444) (lf 48933703852101) (lf 48933703852101)) (lf 15973613744) (lf 112155286634520)) (node (node (lf 15369281669) (lf 8412670170690432434248) (lf 15369281669) (lf 15369281669)) (node (lf 1958095) (lf 8781532989073698357310) (lf 1958095) (lf 1958095)) (lf 3547567) (lf 774704901707366428))) (node (node (node (lf 614411) (lf 126450682773544) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 738665112659066888) (lf 3959873587) (lf 3959873587)) (lf 52232909905947) (lf 3244369)) (node (node (lf 12013723795) (lf 7822320301741961707564) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 7010555464011580047382) (lf 5033730115) (lf 5033730115)) (lf 61029942616103) (lf 1138712)) (node (node (lf 4228112407) (lf 117653516058682) (lf 4228112407) (lf 4228112407)) (node (lf 14564270217) (lf 972867686445547556) (lf 14564270217) (lf 14564270217)) (lf 1728691) (lf 918834384642424856)) (node (node (lf 57727112241189) (lf 8486457149184428113996) (lf 57727112241189) (lf 57727112241189)) (lf 1728595) (lf 3293455) (lf 9150404801462079504412)))) (node (node (node (node (lf 1597573) (lf 8412616103305648078876) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8486529211176512684116) (lf 24741897609229) (lf 24741897609229)) (lf 14295916741) (lf 3326241)) (node (node (lf 647179) (lf 1026932871938015272) (lf 647179) (lf 647179)) (node (lf 105015777091751) (lf 7969849198544423469064) (lf 105015777091751) (lf 105015777091751)) (lf 6241820701) (lf 3342687)) (node (node (lf 118209782145171) (lf 9150611975841031946284) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111478853827) (lf 7969732118148251156512) (lf 117111478853827) (lf 117111478853827)) (lf 66527500509225) (lf 475143)) (node (node (lf 88521290514576) (lf 1117018059967332410) (lf 88521290514576) (lf 88521290514576)) (node (lf 51132727140365) (lf 8191327237512327004198) (lf 51132727140365) (lf 51132727140365)) (lf 16577650871) (lf 1117004865827602456))) (node (node (node (lf 11074084997) (lf 9150566931048665137180) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (lf 14430134423) (lf 3211569)) (node (node (lf 1187857) (lf 16643981352) (lf 1187857) (lf 1187857)) (node (lf 11584834534455803985946) (lf 7010501415318493364236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 122610177982622) (lf 3342703)) (node (node (lf 120407060603027) (lf 1035927976698970166) (lf 120407060603027) (lf 120407060603027)) (node (lf 14430052547) (lf 101165808025632) (lf 14430052547) (lf 14430052547)) (lf 1958119) (lf 16643981319)) (node (node (lf 12013887651) (lf 1026940568519524416) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 936853188446388286) (lf 6376005711) (lf 6376005711)) (lf 1711431637323710524) (lf 819740897712603164))) (node (node (node (lf 79791760605869319544422404) (lf 900819985864507432) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452263) (lf 828750301493461000) (lf 16040452263) (lf 16040452263)) (lf 12691900403601495359512) (lf 3506497)) (node (node (lf 11879456905) (lf 11543199788) (lf 11879456905) (lf 11879456905)) (node (lf 4228341815) (lf 7010483406417541988374) (lf 4228341815) (lf 4228341815)) (lf 59930430971973) (lf 3416479)) (node (node (lf 10537361549) (lf 119858981978166) (lf 10537361549) (lf 10537361549)) (node (lf 48933166948361) (lf 7010528450110397169700) (lf 48933166948361) (lf 48933166948361)) (lf 974947) (lf 136347495235608)) (node (node (lf 56628540153895) (lf 8412679177889687191624) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396576851988690042896) (lf 936856481612562500) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227913) (lf 8043555121041219354652))) (node (node (node (lf 1663115) (lf 119852807749672) (lf 1663115) (lf 1663115)) (node (lf 1466531) (lf 7010510420318724866056) (lf 1466531) (lf 1466531)) (lf 12765561280206010400794) (lf 3391829)) (node (node (lf 1286291) (lf 8043699245025388494892) (lf 1286291) (lf 1286291)) (node (lf 15235326147) (lf 7674701301061115166742) (lf 15235326147) (lf 15235326147)) (lf 16040911075) (lf 10469212171)) (node (node (lf 12819112095) (lf 126450682822714) (lf 12819112095) (lf 12819112095)) (node (lf 972891882211803272) (lf 828759099599880230) (lf 972891882211803272) (lf 972891882211803272)) (lf 958549) (lf 1035927976698888216)) (node (node (lf 26940786647049) (lf 119860458373196) (lf 26940786647049) (lf 26940786647049)) (lf 6107619411) (lf 3277079) (lf 954848888547131420))))) (node (node (node (node (node (lf 155653) (lf 900805692213428252) (lf 155653) (lf 155653)) (node (lf 10920940892388331929608) (lf 126457528238156) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14698602707) (lf 3162395)) (node (node (lf 81000834017446539126980612) (lf 918844280247222312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515699) (lf 6494019600652427411464) (lf 1515699) (lf 1515699)) (lf 122610245001371) (lf 3490135)) (node (node (lf 1745029) (lf 116559775957036) (lf 1745029) (lf 1745029)) (node (lf 15235375299) (lf 8781532967083465801750) (lf 15235375299) (lf 15235375299)) (lf 16577781927) (lf 125353654517800)) (node (node (lf 12819095703) (lf 1026932871938015290) (lf 12819095703) (lf 12819095703)) (node (lf 13893214411) (lf 882806693175001126) (lf 13893214411) (lf 13893214411)) (lf 8121147447) (lf 136347495383064))) (node (node (node (lf 1597587) (lf 8486421093999130017820) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 125358687682646) (lf 97318390292645) (lf 97318390292645)) (lf 1761367) (lf 3309863)) (node (node (lf 1187979) (lf 1026937269984591912) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 7969930263337716285448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832804045) (lf 3457381)) (node (node (lf 117659959279767) (lf 12214288438) (lf 117659959279767) (lf 117659959279767)) (node (lf 125907840344261) (lf 7010510433512864399392) (lf 125907840344261) (lf 125907840344261)) (lf 15973761226) (lf 13690830855)) (node (node (lf 10805805200) (lf 981896874993221696) (lf 10805805200) (lf 10805805200)) (node (lf 114912724082829) (lf 7969786166841337839658) (lf 114912724082829) (lf 114912724082829)) (lf 1693419988264583256) (lf 1117009263874179096))) (node (node (node (lf 1351813) (lf 9150611967044938924060) (lf 1351813) (lf 1351813)) (node (lf 7449468971) (lf 6272523563778688778248) (lf 7449468971) (lf 7449468971)) (lf 1777753) (lf 3424567)) (node (node (lf 2214731785) (lf 819749694476828716) (lf 2214731785) (lf 2214731785)) (node (lf 4362575917) (lf 7969759128750899150860) (lf 4362575917) (lf 4362575917)) (lf 6778806307) (lf 3375481)) (node (node (lf 981870491076804746) (lf 7822338321638029361206) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15503909071) (lf 8191327234213792120864) (lf 15503909071) (lf 15503909071)) (lf 16040911023) (lf 85765799510040)) (node (node (lf 10773348921001831055364) (lf 1035953265466703936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027448523) (lf 972885284000301124) (lf 14027448523) (lf 14027448523)) (lf 210014640652350) (lf 954848888546983964))) (node (node (node (lf 109960827576452) (lf 1035927976698888232) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737416572945) (lf 6125057697579801018376) (lf 35737416572945) (lf 35737416572945)) (lf 1117012018962530504) (lf 3408201)) (node (node (lf 1204243) (lf 954857684640202796) (lf 1204243) (lf 1204243)) (node (lf 105015575691422) (lf 7010501420816051503126) (lf 105015575691422) (lf 105015575691422)) (lf 107598678058756990325784612) (lf 3359103)) (node (node (lf 2214846491) (lf 126456051843126) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745161) (lf 7969786163542802956324) (lf 57730333745161) (lf 57730333745161)) (lf 679987) (lf 954857684640038936)) (node (node (lf 127005875364007) (lf 8486529204579442917448) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448525) (lf 8191327260602071187536) (lf 14027448525) (lf 14027448525)) (lf 3244301) (lf 819740897981153308)))) (node (node (node (node (lf 286731) (lf 10469507100) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 117661971955796) (lf 11745468587) (lf 11745468587)) (lf 14698569875) (lf 3391773)) (node (node (lf 112711552835717) (lf 1026930672914726952) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 792708308187611144) (lf 1499191) (lf 1499191)) (lf 990912328639266970) (lf 3391835)) (node (node (lf 30238650343447) (lf 119858310889516) (lf 30238650343447) (lf 30238650343447)) (node (lf 55531042054213) (lf 7010483408616565243930) (lf 55531042054213) (lf 55531042054213)) (lf 57731273498665) (lf 11543085063)) (node (node (lf 1318945) (lf 1117010363385823290) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 999900283486847014) (lf 14698504387) (lf 14698504387)) (lf 7986798647) (lf 125351036977176))) (node (node (node (lf 2483101701) (lf 9150539909450900865052) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 125358956118106) (lf 792728653582860428) (lf 792728653582860428)) (lf 14564384979) (lf 3195179)) (node (node (lf 1302667) (lf 1026938369496236072) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 8781623031379431981064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6376087639) (lf 3408231)) (node (node (lf 48929945346057) (lf 900819985864589366) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907571875973) (lf 7969786161343779700768) (lf 125907571875973) (lf 125907571875973)) (lf 7315693645) (lf 14362001415)) (node (node (lf 11208532131) (lf 1117004865827602496) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 855785096081817648) (lf 121510062301325) (lf 121510062301325)) (lf 140754200477880) (lf 1035947767908483096))) (node (node (node (lf 188423) (lf 963864884028997672) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 6493929528659879837704) (lf 11879702695) (lf 11879702695)) (lf 66526426882121) (lf 3440955)) (node (node (lf 5436088337) (lf 100067101294636) (lf 5436088337) (lf 5436088337)) (node (lf 35738356244535) (lf 792710507210866700) (lf 35738356244535) (lf 35738356244535)) (lf 15369789603) (lf 3473785)) (node (node (lf 51129505521691) (lf 8043735279319965663286) (lf 51129505521691) (lf 51129505521691)) (node (lf 126458200178888) (lf 6494001601647080685604) (lf 126458200178888) (lf 126458200178888)) (lf 17248690353) (lf 10469212184)) (node (node (lf 15369281699) (lf 8486421118188385828936) (lf 15369281699) (lf 15369281699)) (node (lf 14966972619) (lf 118759604682840) (lf 14966972619) (lf 14966972619)) (lf 3318163) (lf 1035913683047612444))) (node (node (node (lf 106507) (lf 117653516009512) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 7010501413119470108680) (lf 11879686289) (lf 11879686289)) (lf 136354006221000) (lf 3490125)) (node (node (lf 1466515) (lf 1035922479140831276) (lf 1466515) (lf 1466515)) (node (lf 1441187619047604256) (lf 7969741119849947774998) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 125909249589412) (lf 3506559)) (node (node (lf 2080595991) (lf 109955995140154) (lf 2080595991) (lf 2080595991)) (node (lf 13490495625) (lf 7969849213937586257956) (lf 13490495625) (lf 13490495625)) (lf 2023603) (lf 100059450884120)) (node (node (lf 126456052433063) (lf 8043735291414593568844) (lf 126456052433063) (lf 126456052433063)) (lf 14027432081) (lf 3211535) (lf 8043600157037493141532)))) (node (node (node (node (lf 1138821) (lf 7527172387765978988572) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (lf 12544308438262509879364) (lf 3211553)) (node (node (lf 7527046280383705464964) (lf 963882476215304232) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 972878683709308936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6241869901) (lf 3244383)) (node (node (lf 84022336846697872777953286) (lf 126455380754476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97926681079912863791333380) (lf 972862188887408666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500738633) (lf 12214255623)) (node (node (lf 10625473221738958618640) (lf 15435874362) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535388921869) (lf 7674701309857208188966) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743) (lf 963882476215304216))) (node (node (node (lf 4630814725) (lf 119857237147676) (lf 4630814725) (lf 4630814725)) (node (lf 96768634421388) (lf 9150612001129799385178) (lf 96768634421388) (lf 96768634421388)) (lf 14564384919) (lf 3391789)) (node (node (lf 1695903) (lf 1117012562409111592) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 6272568601973985820684) (lf 34638576050203) (lf 34638576050203)) (lf 122610245099727) (lf 3162479)) (node (node (lf 50031738724379) (lf 981884780365217846) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670170696942895236) (lf 936849888300892192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927759) (lf 15301640199)) (node (node (lf 11476983971) (lf 14362001472) (lf 11476983971) (lf 11476983971)) (node (lf 990904631520952460) (lf 972874283515314224) (lf 990904631520952460) (lf 990904631520952460)) (lf 893021) (lf 16643981336))) (node (node (node (lf 79790579942186610048679940) (lf 1116987273641295912) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226795) (lf 6051252706886319079432) (lf 12819226795) (lf 12819226795)) (lf 48933972287513) (lf 3375425)) (node (node (lf 11879456909) (lf 918828887084318764) (lf 11879456909) (lf 11879456909)) (node (lf 4362592303) (lf 6125039690877872898070) (lf 4362592303) (lf 4362592303)) (lf 1859779) (lf 3219847)) (node (node (lf 10478164998020038606860) (lf 117659958689846) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874309) (lf 8191102056431446442020) (lf 57729796874309) (lf 57729796874309)) (lf 140753461969072) (lf 116553870016536)) (node (node (lf 1026915284114751620) (lf 8486457146985404858440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 936853183077679166) (lf 16040845519) (lf 16040845519)) (lf 3383707) (lf 774704902110019612))) (node (node (node (lf 1155211) (lf 136347495383080) (lf 1155211) (lf 1155211)) (node (lf 3959840803) (lf 8781388844198808289288) (lf 3959840803) (lf 3959840803)) (lf 52232909840411) (lf 3260753)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 7969786155846221561878) (lf 1614019) (lf 1614019)) (lf 13208400242012188368994) (lf 125353654517784)) (node (node (lf 6375596055) (lf 119852807749690) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013061) (lf 999889284209819684) (lf 119311039013061) (lf 119311039013061)) (lf 135255098540210) (lf 981884780365135896)) (node (node (lf 26940786663433) (lf 9150539935839179931724) (lf 26940786663433) (lf 26940786663433)) (lf 5839167571) (lf 3326223) (lf 85766202408988)))) (node (node (node (node (lf 1204363) (lf 9150485866255372320796) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 9150611997831264501844) (lf 26941055082509) (lf 26941055082509)) (lf 14832836821) (lf 3195173)) (node (node (lf 385055) (lf 1035940071326973992) (lf 385055) (lf 385055)) (node (lf 105015777091735) (lf 855758702970912776) (lf 105015777091735) (lf 105015777091735)) (lf 6241755165) (lf 3514795)) (node (node (lf 118209782210711) (lf 900819985864540214) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907571876035) (lf 8191093047033168429088) (lf 125907571876035) (lf 125907571876035)) (lf 16040878283) (lf 475147)) (node (node (lf 88521290514576) (lf 13422362688) (lf 88521290514576) (lf 88521290514576)) (node (lf 59928820162573) (lf 972868785957175334) (lf 59928820162573) (lf 59928820162573)) (lf 1117028512710705334) (lf 981901273039798296))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 9150621013826612281444) (lf 4228259887) (lf 4228259887)) (lf 16577716439) (lf 3244337)) (node (node (lf 1140957193) (lf 1035953265466703912) (lf 1140957193) (lf 1140957193)) (node (lf 11584834533905444192282) (lf 7969732107153134878732) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 122610177917086) (lf 3482023)) (node (node (lf 120407194820755) (lf 1116992771199598646) (lf 120407194820755) (lf 120407194820755)) (node (lf 15503794371) (lf 7231979448788838760480) (lf 15503794371) (lf 15503794371)) (lf 1958095) (lf 16643981323)) (node (node (lf 15235113123) (lf 1035947767908483136) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 972881985465417790) (lf 7449747535) (lf 7449747535)) (lf 2105565) (lf 85765799608348))) (node (node (node (lf 79791760605869320014209030) (lf 963870381587218472) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040583343) (lf 7010483398720960593928) (lf 16040583343) (lf 16040583343)) (lf 119311441764553) (lf 3522881)) (node (node (lf 14026940553) (lf 1026915279751823404) (lf 14026940553) (lf 14026940553)) (node (lf 12819284142) (lf 7231844335302459260950) (lf 12819284142) (lf 12819284142)) (lf 57731139018789) (lf 3441021)) (node (node (lf 10805813389) (lf 8412697182392592056374) (lf 10805813389) (lf 10805813389)) (node (lf 57729259970569) (lf 7969759141945038684196) (lf 57729259970569) (lf 57729259970569)) (lf 974931) (lf 819749693805658136)) (node (node (lf 88858040197222780681601030) (lf 119860189937736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1513254010252525584) (lf 8191327254005001420868) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3260681) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 524328) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 7969741112153366380552) (lf 1466515) (lf 1466515)) (lf 122610379350219) (lf 3424597)) (node (node (lf 14295474323) (lf 112161729380396) (lf 14295474323) (lf 14295474323)) (node (lf 1663171) (lf 7969849206241004863510) (lf 1663171) (lf 1663171)) (lf 15504007335) (lf 1116978477548142599)) (node (node (lf 14966595743) (lf 136347495432250) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 7010555472807673069606) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 1116992771199516696)) (node (node (lf 57727649128485) (lf 8412697194487219961932) (lf 57727649128485) (lf 57727649128485)) (lf 14430150867) (lf 3326231) (lf 981870486714007580))))) (node (node (node (node (node (lf 286725) (lf 918820090991345692) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (lf 14430134467) (lf 3195163)) (node (node (lf 112711552868493) (lf 954873077803057192) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466533) (lf 828759097586614280) (lf 1466533) (lf 1466533)) (lf 999920078253867210) (lf 3227993)) (node (node (lf 116558702723204) (lf 9150539918246993887276) (lf 116558702723204) (lf 116558702723204)) (node (lf 1613893) (lf 936831192845123606) (lf 1613893) (lf 1613893)) (lf 1108016365720846502) (lf 126453166161960)) (node (node (lf 14966579351) (lf 14227767354) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 909828290939273254) (lf 120410282221763) (lf 120410282221763)) (lf 974951) (lf 109955995140120))) (node (node (node (lf 1597603) (lf 9150503880653881835548) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 126458199326806) (lf 97318390292621) (lf 97318390292621)) (lf 52232775720983) (lf 3326247)) (node (node (lf 1302673) (lf 1035944469373550632) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 936823496263729160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832803997) (lf 3506533)) (node (node (lf 963870386419851410) (lf 1026920777309962294) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 112713432342661) (lf 7969741125347505913888) (lf 112713432342661) (lf 112713432342661)) (lf 15973761194) (lf 13690830859)) (node (node (lf 2617548835) (lf 13690830912) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 792726999885283370) (lf 121509793849541) (lf 121509793849541)) (lf 1693419988130267224) (lf 14362001432))) (node (node (node (lf 1613957) (lf 94562295316520) (lf 1613957) (lf 1613957)) (node (lf 4228243495) (lf 6493884492663606050824) (lf 4228243495) (lf 4228243495)) (lf 48934106603593) (lf 3522871)) (node (node (lf 3288473609) (lf 7379517379178834346028) (lf 3288473609) (lf 3288473609)) (node (lf 4362575901) (lf 765688909446594572) (lf 4362575901) (lf 4362575901)) (lf 15504023779) (lf 3408249)) (node (node (lf 981871590588432522) (lf 8043699250522946633782) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117661570236610) (lf 972865487422292000) (lf 117661570236610) (lf 117661570236610)) (lf 17248936145) (lf 85766202163224)) (node (node (lf 10773348923201055662084) (lf 8043699260418551283784) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1712335) (lf 107764488405060) (lf 1712335) (lf 1712335)) (lf 210014640521278) (lf 981870486713860124))) (node (node (node (lf 13422895236) (lf 1116992771199516712) (lf 13422895236) (lf 13422895236)) (node (lf 91880723694654925561987088) (lf 6272631650169745866760) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311374647496) (lf 3162443)) (node (node (lf 1812127763) (lf 981879282807078956) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 7969732112650693017622) (lf 35738356162593) (lf 35738356162593)) (lf 107598678076773038304034852) (lf 3383707)) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (node (lf 99135754527527676485861384) (lf 792723701350400036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13651122103079349665842) (lf 981879282806915096)) (node (node (lf 100067236438178) (lf 9150611991234194735176) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027448521) (lf 972891875701358672) (lf 14027448521) (lf 14027448521)) (lf 3260685) (lf 819740898383806492)))) (node (node (node (node (lf 286739) (lf 1026906483658850332) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 9150548947436481200212) (lf 11611234467) (lf 11611234467)) (lf 1744981) (lf 3440925)) (node (node (lf 112711552966797) (lf 1035937872303685672) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 855785093397463048) (lf 34638307581975) (lf 34638307581975)) (lf 999919527894007962) (lf 3490139)) (node (node (lf 47832447000599) (lf 8412697176895033917484) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042086981) (lf 828753601236353050) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755017) (lf 1026915282369413164)) (node (node (lf 35736342749213) (lf 14630469690) (lf 35736342749213) (lf 35736342749213)) (node (lf 8043708269824413548682) (lf 101166210678822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986667575) (lf 126450682822680))) (node (node (node (lf 4630585349) (lf 8043744272225569259548) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470564) (lf 126458467762266) (lf 96768634470564) (lf 96768634470564)) (lf 14967054551) (lf 3244331)) (node (node (lf 1433739) (lf 1117010363385823272) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 999873891047030792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6376087631) (lf 3424615)) (node (node (lf 48930482233353) (lf 918834384642506806) (lf 48930482233353) (lf 48930482233353)) (node (lf 8412670172896167502018) (lf 855785095008075808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693613) (lf 14362435670)) (node (node (lf 11476967587) (lf 981901273039798336) (lf 11476967587) (lf 11476967587)) (node (lf 990906280989769924) (lf 101166881767472) (lf 990906280989769924) (lf 990906280989769924)) (lf 136905708208312) (lf 1117012562409111576))) (node (node (node (lf 319495) (lf 981879282806915112) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 828744803935240200) (lf 12819243183) (lf 12819243183)) (lf 48934106505241) (lf 3506491)) (node (node (lf 5436219409) (lf 8412535047308448284716) (lf 5436219409) (lf 5436219409)) (node (lf 4362592315) (lf 855785093665898508) (lf 4362592315) (lf 4362592315)) (lf 1892579) (lf 3506553)) (node (node (lf 33537051025421) (lf 116560447045686) (lf 33537051025421) (lf 33537051025421)) (node (lf 126458200178882) (lf 828753601907441700) (lf 126458200178882) (lf 126458200178882)) (lf 17181819088) (lf 94560953106456)) (node (node (lf 11611185285) (lf 9150503904843137646664) (lf 11611185285) (lf 11611185285)) (node (lf 16040714443) (lf 7969876249829001691198) (lf 16040714443) (lf 16040714443)) (lf 3449251) (lf 1116978477548240924))) (node (node (node (lf 221195) (lf 475176) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 7969732104954111623176) (lf 97318457409680) (lf 97318457409680)) (lf 136354006204616) (lf 3178833)) (node (node (lf 1728659) (lf 1116987273641459756) (lf 1728659) (lf 1728659)) (node (lf 1441187618913386528) (lf 747680008495218710) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15369535652) (lf 3539327)) (node (node (lf 4228112411) (lf 112155286831162) (lf 4228112411) (lf 4228112411)) (node (lf 14564335817) (lf 855774096133701668) (lf 14564335817) (lf 14564335817)) (lf 1859795) (lf 100059853537304)) (node (node (lf 26940786663461) (lf 116561923440716) (lf 26940786663461) (lf 26940786663461)) (lf 14027399313) (lf 3244303) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 8043681221830785957916) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 126458065109076) (lf 26941055131685) (lf 26941055131685)) (lf 12544308438262711230532) (lf 3244321)) (node (node (lf 7527046286980775231620) (lf 981896874993221672) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503480342) (lf 101164197412872) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6241869853) (lf 3277151)) (node (node (lf 84023517438318590189256710) (lf 136350985551916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97926681115943860034904068) (lf 6125057710773940551712) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66527500738601) (lf 12214255627)) (node (node (lf 10625612834976808796176) (lf 16643981370) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 42336231399437) (lf 7969849215037097885734) (lf 42336231399437) (lf 42336231399437)) (lf 16577781975) (lf 13690830872))) (node (node (node (lf 9463472261) (lf 8412697168098940895260) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (lf 14967038163) (lf 3457325)) (node (node (lf 1695919) (lf 15301640232) (lf 1695919) (lf 1695919)) (node (lf 11584834534455804051498) (lf 6493929530858903093260) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 122610177982670) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 12214337590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172895966150788) (lf 972878685319921696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927727) (lf 15435874311)) (node (node (lf 12013854883) (lf 1026938369496236096) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989720716) (lf 882809992917844030) (lf 990906280989720716) (lf 990906280989720716)) (lf 892989) (lf 1035953265466703896))) (node (node (node (lf 79791760533807327459983364) (lf 100059450884136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 6125039683181291503624) (lf 16040452267) (lf 16040452267)) (lf 66526426865689) (lf 3408193)) (node (node (lf 14026940557) (lf 954857684640153644) (lf 14026940557) (lf 14026940557)) (node (lf 4362592287) (lf 6493974572352735019030) (lf 4362592287) (lf 4362592287)) (lf 1859747) (lf 3375485)) (node (node (lf 10478164998020239958028) (lf 8412679167994082541622) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 44535120437257) (lf 747687705076613156) (lf 44535120437257) (lf 44535120437257)) (lf 17181573296) (lf 327704)) (node (node (lf 1368103) (lf 9150539933640156676168) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 972881980096708670) (lf 1712209) (lf 1712209)) (lf 3178761) (lf 7379472334386467536924))) (node (node (node (lf 1269899) (lf 109955995140136) (lf 1269899) (lf 1269899)) (node (lf 3959840787) (lf 6494001586253917896712) (lf 3959840787) (lf 3959840787)) (lf 12765570287955625001034) (lf 3342673)) (node (node (lf 12013756563) (lf 8412616112101741101100) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 855785094336987158) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798886) (lf 136348770959384)) (node (node (lf 10805829787) (lf 524346) (lf 10805829787) (lf 10805829787)) (node (lf 119310502109321) (lf 1071946878650482724) (lf 119310502109321) (lf 119310502109321)) (lf 991349) (lf 12214255640)) (node (node (lf 57727649128487) (lf 8043744298613848326220) (lf 57727649128487) (lf 57727649128487)) (lf 6107603027) (lf 3162391) (lf 900805692213379100)))) (node (node (node (node (lf 1335435) (lf 8043699236229295472668) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 119861129461846) (lf 33538393350157) (lf 33538393350157)) (lf 14564368581) (lf 3211559)) (node (node (lf 647199) (lf 963886874261880872) (lf 647199) (lf 647199)) (node (lf 101717107859607) (lf 7674728314962298044424) (lf 101717107859607) (lf 101717107859607)) (lf 14832853205) (lf 3375461)) (node (node (lf 100066162565266) (lf 918834384642457654) (lf 100066162565266) (lf 100066162565266)) (node (lf 125907840311491) (lf 738678306798600224) (lf 125907840311491) (lf 125907840311491)) (lf 16040878251) (lf 1138746)) (node (node (lf 10805821596) (lf 1026930672914726976) (lf 10805821596) (lf 10805821596)) (node (lf 51132458639373) (lf 999890383721447462) (lf 51132458639373) (lf 51132458639373)) (lf 2039929) (lf 14227767320))) (node (node (node (lf 1155205) (lf 126454307012636) (lf 1155205) (lf 1155205)) (node (lf 7449485359) (lf 101165808132128) (lf 7449485359) (lf 7449485359)) (lf 14967038103) (lf 3309873)) (node (node (lf 2214731789) (lf 1117018059967332392) (lf 2214731789) (lf 2214731789)) (node (lf 4362575931) (lf 738667311682322444) (lf 4362575931) (lf 4362575931)) (lf 122609909481630) (lf 3391859)) (node (node (lf 711654513434574986) (lf 7527172402059630149686) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14430101705) (lf 7969849211738563002400) (lf 14430101705) (lf 14430101705)) (lf 1958063) (lf 16644137080)) (node (node (lf 8338730055520019054755) (lf 15301640256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989323) (lf 999903583229689918) (lf 6375989323) (lf 6375989323)) (lf 2097372) (lf 85766202261532))) (node (node (node (lf 110510650499205) (lf 981884780365135912) (lf 110510650499205) (lf 110510650499205)) (node (lf 1450033) (lf 7231844327605877866504) (lf 1450033) (lf 1450033)) (lf 136903762043093) (lf 3547567)) (node (node (lf 11879587985) (lf 1116987273641410604) (lf 11879587985) (lf 11879587985)) (node (lf 12819284126) (lf 720658410730946582) (lf 12819284126) (lf 12819284126)) (lf 59930162274341) (lf 3473789)) (node (node (lf 14832378013) (lf 8486484158687564480566) (lf 14832378013) (lf 14832378013)) (node (lf 57730333810761) (lf 765702103586127908) (lf 57730333810761) (lf 57730333810761)) (lf 974899) (lf 94561892663320)) (node (node (lf 88859811084653856798556166) (lf 125357748158536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513254010252492816) (lf 972885278631592004) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3293449) (lf 8412490002516081475612))) (node (node (node (lf 42334217805837) (lf 125351036977192) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 8191102041038283653128) (lf 12282388643) (lf 12282388643)) (lf 121510733439179) (lf 3490133)) (node (node (lf 1745043) (lf 8486421102795223040044) (lf 1745043) (lf 1745043)) (node (lf 1728707) (lf 855766399552307222) (lf 1728707) (lf 1728707)) (lf 16577847527) (lf 94567328481320)) (node (node (lf 10671579287) (lf 13422362682) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 7969786164642314584102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 991351) (lf 4295442456)) (node (node (lf 57727112224777) (lf 8486484170782192386124) (lf 57727112224777) (lf 57727112224777)) (lf 14698586323) (lf 3424537) (lf 10469457948))))) (node (node (node (node (node (lf 548869) (lf 954848888547180572) (lf 548869) (lf 548869)) (node (lf 10994466657705893576714) (lf 8486529206778466173004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14430134419) (lf 3277083)) (node (node (lf 95118293049477) (lf 963880277192015912) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515685) (lf 7010555456314998652936) (lf 1515685) (lf 1515685)) (lf 999920078253867162) (lf 3342681)) (node (node (lf 1237015) (lf 8043744281021662281772) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 972859989864153110) (lf 46734412161093) (lf 46734412161093)) (lf 66527500755045) (lf 136348770959400)) (node (node (lf 14966841503) (lf 1117009263874179130) (lf 14966841503) (lf 14966841503)) (node (lf 13758980291) (lf 936849888703545382) (lf 13758980291) (lf 13758980291)) (lf 974935) (lf 119852807749656))) (node (node (node (lf 873787397950750852) (lf 116558702215196) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 95119232770189) (lf 136353804124246) (lf 95119232770189) (lf 95119232770189)) (lf 103367511432038939215151126) (lf 3408169)) (node (node (lf 1433745) (lf 1117009263874179112) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 8191327221019652587528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738461) (lf 3539301)) (node (node (lf 18143619768329) (lf 1035927976698921014) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377215173) (lf 747685506053357600) (lf 125908377215173) (lf 125908377215173)) (lf 15973564586) (lf 13691347020)) (node (node (lf 2886000675) (lf 1026932871938015296) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 855785095679164458) (lf 112713566560397) (lf 112713566560397)) (lf 136905775325369) (lf 14630469656))) (node (node (node (lf 13221798021) (lf 918828887084204072) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 6051207670890045292552) (lf 7449468967) (lf 7449468967)) (lf 66526426882133) (lf 3359035)) (node (node (lf 5435957257) (lf 7527091331768779194412) (lf 5435957257) (lf 5435957257)) (node (lf 4094009373) (lf 7010555458514021908492) (lf 4094009373) (lf 4094009373)) (lf 1876195) (lf 3424633)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 126457663258818) (lf 8781623044573571514400) (lf 126457663258818) (lf 126457663258818)) (lf 17248936113) (lf 954848888546885656)) (node (node (lf 11611185315) (lf 112163608428616) (lf 11611185315) (lf 11611185315)) (node (lf 14966989007) (lf 114361558171728) (lf 14966989007) (lf 14966989007)) (lf 2105593) (lf 10469310492))) (node (node (node (lf 13422952585) (lf 4295442472) (lf 13422952585) (lf 13422952585)) (node (lf 11215841098488869093392) (lf 6493992579054663139336) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 136354006221012) (lf 3195211)) (node (node (lf 1237139) (lf 11543248940) (lf 1237139) (lf 1237139)) (node (lf 1441187619047702576) (lf 738672809240461334) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15369781444) (lf 3408255)) (node (node (lf 4228128799) (lf 8486529194683838267446) (lf 4228128799) (lf 4228128799)) (node (lf 14027399365) (lf 855785095276511268) (lf 14027399365) (lf 14027399365)) (lf 2023651) (lf 11543085080)) (node (node (lf 126455515504802) (lf 9150620998433449492552) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027432137) (lf 999917871512141912) (lf 14027432137) (lf 14027432137)) (lf 3326221) (lf 7527091322972686172188)))) (node (node (node (node (lf 548883) (lf 1035913683047809052) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 119860995244116) (lf 11745452195) (lf 11745452195)) (lf 102762974726248130400632900) (lf 3490077)) (node (node (lf 6346382602072256233604) (lf 1117002666804314152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437260579116744491030) (lf 882806691161735176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1810525) (lf 3162463)) (node (node (lf 47832446984211) (lf 8486484153190006341676) (lf 47832446984211) (lf 47832446984211)) (node (lf 55531042021381) (lf 855785094605422618) (lf 55531042021381) (lf 55531042021381)) (lf 66527500754985) (lf 1116987274916986924)) (node (node (lf 35736342732825) (lf 1026940568519524410) (lf 35736342732825) (lf 35736342732825)) (node (lf 1679437) (lf 1071957877524906022) (lf 1679437) (lf 1679437)) (lf 16712130791) (lf 13422362648))) (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470540) (lf 136354072559706) (lf 96768634470540) (lf 96768634470540)) (lf 122610110881943) (lf 3260715)) (node (node (lf 1695883) (lf 14630469672) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 1071931485487693832) (lf 16711622839) (lf 16711622839)) (lf 6376087583) (lf 3457383)) (node (node (lf 1261056276323049480) (lf 954863182198341686) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 7822338331541218279556) (lf 882806692772347936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315497005) (lf 14630469643)) (node (node (lf 12013838499) (lf 14227767360) (lf 12013838499) (lf 12013838499)) (node (lf 936861435992506508) (lf 7969849220534656024624) (lf 936861435992506508) (lf 936861435992506508)) (lf 140754200232120) (lf 15301640216))) (node (node (node (lf 1122313) (lf 11543085096) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 7010438362724686807048) (lf 16040468655) (lf 16040468655)) (lf 66526426882073) (lf 3522875)) (node (node (lf 9731940489) (lf 94562295431212) (lf 9731940489) (lf 9731940489)) (node (lf 35738356211759) (lf 936849886958714892) (lf 35738356211759) (lf 35738356211759)) (lf 15504007363) (lf 3539321)) (node (node (lf 51129505521677) (lf 8412670160794827784246) (lf 51129505521677) (lf 51129505521677)) (node (lf 1646665) (lf 7010510435711887654948) (lf 1646665) (lf 1646665)) (lf 17181819056) (lf 109955994943512)) (node (node (lf 15369347237) (lf 116561655005256) (lf 15369347237) (lf 15369347237)) (node (lf 1827023) (lf 882809987549134910) (lf 1827023) (lf 1827023)) (lf 3514795) (lf 6715389547731715719196))) (node (node (node (lf 352267) (lf 125351036928040) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 8191093033839028895752) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3211601)) (node (node (lf 10403111059) (lf 7527172396562072010796) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 6494019608349008805910) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 4295163911)) (node (node (lf 6375596059) (lf 116553870213178) (lf 6375596059) (lf 6375596059)) (node (lf 14027399305) (lf 8191327236412815376420) (lf 14027399305) (lf 14027399305)) (lf 1859763) (lf 900819985864507416)) (node (node (lf 22542605918217) (lf 8412670172889455689804) (lf 22542605918217) (lf 22542605918217)) (lf 941365585509941392) (lf 3260687) (lf 8412535038512355262492)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (lf 14564368595) (lf 3277089)) (node (node (lf 385035) (lf 13690830888) (lf 385035) (lf 385035)) (node (lf 101717107957911) (lf 7231979435594699227144) (lf 101717107957911) (lf 101717107957911)) (lf 6241820749) (lf 3318163)) (node (node (lf 84023517546408279848181766) (lf 8486529189186280128556) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 112713432342723) (lf 6493992592248802672672) (lf 112713432342723) (lf 112713432342723)) (lf 57731139051561) (lf 112159514787898)) (node (node (lf 10625612834976808763408) (lf 1035953265466703930) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 44535388872717) (lf 855775195645329446) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943) (lf 1035940071326973976))) (node (node (node (lf 1122437) (lf 8486484144393913319452) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (lf 122609976631447) (lf 3178801)) (node (node (lf 927837191354318986) (lf 15435874344) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11584834534455804051482) (lf 828750301761896460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1004422578034032798) (lf 3309935)) (node (node (lf 120407194837147) (lf 1026920777310011446) (lf 120407194837147) (lf 120407194837147)) (node (lf 8412670172896167501956) (lf 999900283084193824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1648378493358686254) (lf 15435874315)) (node (node (lf 15235080355) (lf 14630469696) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 909831590682116158) (lf 5436465227) (lf 5436465227)) (lf 761917) (lf 774704900767809564))) (node (node (node (lf 79791760605864921497911300) (lf 100059853537320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 6493974564656153624584) (lf 12819226791) (lf 12819226791)) (lf 66526426767385) (lf 3440961)) (node (node (lf 10805715081) (lf 981879282807029804) (lf 10805715081) (lf 10805715081)) (node (lf 34638576148527) (lf 828750302432985110) (lf 34638576148527) (lf 34638576148527)) (lf 1876069) (lf 3391869)) (node (node (lf 10805813403) (lf 9150548930943806783542) (lf 10805813403) (lf 10805813403)) (node (lf 57730333745221) (lf 8781397866791225835556) (lf 57730333745221) (lf 57730333745221)) (lf 958547) (lf 125351036780568)) (node (node (lf 30239321546787) (lf 117661166649416) (lf 30239321546787) (lf 30239321546787)) (node (lf 12396576851988690042896) (lf 7969930296323065118788) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211529) (lf 7527046286976412385308))) (node (node (node (lf 1400971) (lf 116553870213160) (lf 1400971) (lf 1400971)) (node (lf 1499315) (lf 828753600028393480) (lf 1499315) (lf 1499315)) (lf 12765570287955625000986) (lf 3375445)) (node (node (lf 14161240211) (lf 9150485875051465343020) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 972878684648833046) (lf 14161584323) (lf 14161584323)) (lf 13208400238713586335782) (lf 774704907143184412)) (node (node (lf 10805829783) (lf 125351036977210) (lf 10805829783) (lf 10805829783)) (node (lf 119311039013001) (lf 828755801064947750) (lf 119311039013001) (lf 119311039013001)) (lf 958565) (lf 1026920777309929496)) (node (node (lf 57727112241161) (lf 117661435084876) (lf 57727112241161) (lf 57727112241161)) (lf 5704933395) (lf 3227927) (lf 918820090991296540)))) (node (node (node (node (lf 1597579) (lf 112160655638556) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 8412697199984778100822) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14832804037) (lf 3227943)) (node (node (lf 647215) (lf 981901273039798312) (lf 647215) (lf 647215)) (node (lf 135802102669463) (lf 7969876220142187741192) (lf 135802102669463) (lf 135802102669463)) (lf 14832853197) (lf 3391845)) (node (node (lf 117658348609682) (lf 963870381587251254) (lf 117658348609682) (lf 117658348609682)) (node (lf 125908377182403) (lf 6494001599448057430048) (lf 125908377182403) (lf 125908377182403)) (lf 16040681643) (lf 524299)) (node (node (lf 88521290514576) (lf 1117002666804314176) (lf 88521290514576) (lf 88521290514576)) (node (lf 100344827939107644646129676) (lf 1071947978162110502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13872496543863466164312) (lf 1026937269984591896))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 101166210785318) (lf 3154468903) (lf 3154468903)) (lf 16577650839) (lf 3359031)) (node (node (lf 3288473613) (lf 1117019159478976552) (lf 3288473613) (lf 3288473613)) (node (lf 4094124077) (lf 828753600296828940) (lf 4094124077) (lf 4094124077)) (lf 1859683) (lf 3539315)) (node (node (lf 8043492070650799079562) (lf 109963377180726) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15503909065) (lf 7969876233336327274528) (lf 15503909065) (lf 15503909065)) (lf 16040911055) (lf 1035953267949748324)) (node (node (lf 1351717) (lf 15435874368) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 104465953521726) (lf 7449731147) (lf 7449731147)) (lf 7449862207) (lf 900805692213231644))) (node (node (node (lf 9664798852) (lf 12214255656) (lf 9664798852) (lf 9664798852)) (node (lf 35737416622121) (lf 8191075019440519381000) (lf 35737416622121) (lf 35737416622121)) (lf 136903762043081) (lf 3195205)) (node (node (lf 14027071633) (lf 900814488306450476) (lf 14027071633) (lf 14027071633)) (node (lf 12819218590) (lf 6272631657866327261206) (lf 12819218590) (lf 12819218590)) (lf 107598678076773038304280644) (lf 3506557)) (node (node (lf 14832345229) (lf 9150566945342316298294) (lf 14832345229) (lf 14832345229)) (node (lf 48933703852041) (lf 828759099465662500) (lf 48933703852041) (lf 48933703852041)) (lf 811091) (lf 94562295316504)) (node (node (lf 88859811120685952352403462) (lf 126457259802696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513254010118275088) (lf 8781623064364780814404) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3326217) (lf 8486276978811053899804))) (node (node (node (lf 80999653353768227677749252) (lf 126450682822696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 747672311913824264) (lf 12282388627) (lf 12282388627)) (lf 121510733373595) (lf 3539285)) (node (node (lf 1286277) (lf 9150503889449974857772) (lf 1286277) (lf 1286277)) (node (lf 1859779) (lf 7969876227838769135638) (lf 1859779) (lf 1859779)) (lf 135805726941351) (lf 327687)) (node (node (lf 12819095707) (lf 1026930672914726970) (lf 12819095707) (lf 12819095707)) (node (lf 12175202411205714526218) (lf 792724800862027814) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121147495) (lf 112155286781976)) (node (node (lf 57727649128457) (lf 9150566957436944203852) (lf 57727649128457) (lf 57727649128457)) (lf 14295916739) (lf 3490073) (lf 1026906483658801180))))))
set_option maxRecDepth 524288 in
private def p21866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x138a0edc04d03b5020e0358082840f01bc103413580da04d203fc06b00fd0dfe038837e83bb01340ee41158096045208bc04b022d0df6038837c810301ac04044158af21052209c579082510462bc84108b4315d42d045a58aea1692207c579081d0826037820889cb15dc27244df8aee137a270c57709c11ab636486ac8c871b2432145fd8d9217f2350c6c90d411ace36c86d68c671b64319460b8db2182a342c6c10d091a6e3688cba8ccb1b44359465d8da2199232dc65d0cb5193e32e864e8c53197431446018cba180233ec69b0cf919ae34d866a8c1f1a6c30746af8d761aba351c6bb0d451aa637286a88ca3194435c46998ca21a62343c6510d0d19d632886748cc3194433046978d2e1ada34ac6b50d29185e35a86168cbf1b4c32f461b8da6186a2dcc6e10b711b7636f85b88daf1b5c2dc46d58daa16e236dc6dd0b711afe36d85b88acb1afc2b2411381ca012c0894c2f80ee30ba1c6c079071902560398094812701cc049421180ee0842600c077180102460398090811f01cc0474bf180ea2fc209fc075027d04f603a813c828701d40a14cdb8b1e312a60fc2fb183d3366096819299af134c013493382ee319a317c0e7189e04721edc66d07b5181e317860692432484166893299ab0f9c1d646038da2180a669c06b017e086c017807e866b008c19a4cd181d2009a667c177016d215e0d581d2807300e403145ef82ee0682050c5ef0141215642a8856998b03846624ccd81c20f1c05b47e38fc60b443f94069807601a2646c0351919332e2ba82dc8ccf1b4c33345e98866047a002c049014217a436885d500ae0014311426b84d602da31ec0a10c7a0452664c35507ad331e1e784ba998b0f1405b4cc38052020a2f6c0a10bda324402b45f38be60282660c41d08d932fe0248127022932f66488670997717a405046238c46077235ec6d90d7a159242ac2cd10a932e61668922923f0b4448f45d98bb21b0430a81968c77324431d4cb785e60d1265ac2cd124131860508c61032d32ce33683dc8bd717ac0504c0f877202841ee8c0f0bd132c664e82ec995f034c1364cad809202ec03f8055195732442f146eb8aea1baa654c2c304c20bb2653c2bd059a0b9a652c17302e2313415b8ca38dce192636c86488c5f1ad43174c11806e3042650c6750ca2179a64fc0d3045209b2643c07301a608a46434c9d8d8e195a64dc0dd034132662d085b90d8a1b6436b4c4f814a31fa2d1c57507ea115424885a28b9f173c33e46eb8afa1682345c6d90d15191e63686470dca313a363c6c90d8d17c62f880a08d071a0c34d86ea8cf31b6433c4c9781b231fa623c2e7188e191a64ac50717fd31b613882d9056d317e0688c5e8c4305fc16f41df809a17bc31080a10a66077a315c207014231b4315461f8d82187a649c61519231b042ec4c8f806e0dc40324c8d819e017a645c6e50c8d18e6315863904cd178636985e08c6f18dc1334c898dc61712601c575189a1b8e2dc8c030dc5321e01f808e990b0dbc0304c81809a3202030c03700c1320e2f680a09903069c0ee46398da618e263fc03700bd31f631e80a08bef1b042fb463d8bee1b042f645cb8b9618f262fc07302b6317a2fac6d10be931ee02585c898f31ad43034c7786ce0cc2129c25305bd31d614582da822705ac0894c7384ae0aa2638c043184d1816369860498af029462b4c6f8cda0f5a636c6d30bd531ae0bc824d05bd31866308610828301d40a04c69814a09b22e4c0a10bd21724308819298cf039c08e45f98bf21ad43104c658bea1b442ea46238c4602842e585f098c70dd4032414580ea03bc0a24637814218dc630c6d10bd1317e01e808e85c7029405382e298bb0abc2d54c5b84ae31660d581e698af029c16f4c558afa170c5fb859e97f701d40a242dd8afa2fea16dc2dd01620b6a629c0b305bd31461908645894610822e8c5d10c8906d60da81b70ae5168e208867d0b46173e2e786cc989f194c1744151826605422e9c6c30ba61b8c626c57d0b89173636385cd0cae0b9a61ec187187a0b7a32cc65905d1312e2e385a8989306bc0134c478ba6194a622c6530ba61b8c621c5890b8931061748293187f194c31fc6e50c7d30f605a84bc987715d42d14c39893e16f261bc10d05251836306867b8d9219ea2ffc5cf0bfd1a36346869b0c991a263728688986b03741364c338b9a190c14946818dca1a02618c10d084d30be1298210985b127c1c483ac98571624168829098530054011832e984f036402f4c0d85f63032612c0a5015212ea60ecc1d0b5912de1e78185087a12da611c3470b2a0d12610c0af004d06c62dc86a10d921b6a0d7c1af036215ca60fc3c9068930762c884b4983716a42c78591069930662b3856d0881305e1e3817b096d30562c785ac982705dc0cd4c1181ae017a347c6d10d1d068e0738104833b068c052819c833f02c40cf4c0f8da219b2606c07907920e32605c17b033512e61e2836705e60d1a25ac4b9016612d2604c5b905ce1b5c36c8654980f07440e58026980b129c2de4c038dca1b52600c1b304212ffe2ba85a109c22ff6362869f8db21a7a31ac5b90c6a1aec36e4bfb8b422fe62e18bf78d862fd637286e297e715d42c0844f0b452fc607b813e97df15d42c185a288030ffc200802697db09c41658beb857a0ad22cfc5750b3d) (q (ReplayFast.packedGroup 6 0x121a722c1811af5054624a81509c8713440134e1985e6339a1bec2f107220df230ec3cb1c31076e26983870a4506960d281db0386186c30e4e418082023a71fc449089e285a71ec06700ca02a400c83449c7714ac26f4de98afe13046f485a09c7314ac5ff4e3787e2103a71ac49107ea103a719c5c117ee30ea311c1a50c4517362e685a49c63120c09f4e2f893e0ec2716c21b010538ae2c08c3a990308fc6404e298ba61baa311c1ed0c45389e2488dc09c4b13142744a8b951629fa711c4c109bd38862a285bc9c3f14c470ec57d0b81386e1c485229c33120c25d4e17811a0ed2626c2cd189918f60b5863c9c2b12742de4e13805a0154189c3130cbe175a6eac52d1ba938461f9840e8c7707b40f78a8884cf18ec1334e0f8cbe0c42526ca93025229326c0c58f1b0138361688c431c170b9c704c65b0dd92a2e0f68a8a9c0f088c1364e05894216f2701c1f303de2d7a311c2390c4538062b68571037917a60be85e89bff12942104cc3998619c2631c03b18c537f661083469bf70f441a34df9816602a40d04df785ea0e32641c23d017e320a6fac1b503c917c602581730be137ce2418c0c8967127c1c084b28c63081c31886510a6d1c1638285369be335342d24def8cf6195a6f6c51b0ae537ae0f3801d016d37a6362869f09bd379e1fd8de58b3215ca6f1c03700c937862308c509bbf157c2084ddd87120eca6edc4c509cd35be27484e7008e35ba6ecc08d045d0cae18d832b004d0cd600a833499f314b416181c104c20882314c07900ee33e2100c6a70c5208026e2c4991b89375e274856f051137560e084e49ba72fd42e14dd1894e0ec2394c52f0e51373e29885c29b9b1acc6e5c6c50b4937262dc864f18d936be03c80770a5633b4386473f80e601dc6d747058d2e17c216ec57505b20b72381c73f0e06141c382473f8a1e145439f4d499a921afa563c219042a2b1a6dbc0af015601e403a8db7097a122255ccab9042e2d826e3c6bf0d8e354a394c07900ee14b43944dc187ea104261bc07900ea12746e0458d8b1a30da6e2c3f3089210426e1c01b002604126e0c3fd0915014e01480529b7f1b6c35184de9b5f073c11846e38dc6170a394cced0e512c3e6d78b0e9b77160c6dd4dbd8c921902619cc330dd136ee1498c3b1b7317443674db780f201d46dac403091536ce014805519561ad2620c2bd0b0609c41658c409b63173c2084d559aaa1afa6b5cd6b081d36be5668149165936b612881b303cd36ae1ad81fd09b6222a6d4c24b18b1369e4518891061222126d2c1b9037615ca31ec0e50c79368e0ff8b8c9b430a8408e4d9f88720bf41a64d9d8256045a6cdc17f027936662c285c29b2f03746cac17b016d364e12482231b2306b4108455d8046361c2008104852b011c679428f851e157414a4d8f80520e4c0404d8d88e60df2126c24d04d90b8612682e09b1732f41ec463d809618f26c4c047004d361e2678d858b2e15ca19bc3c9066d31f60b28c7d022d024e06980929b070b645f78bf70b891fe63fc82c512dd1aa626084e08d3b1aa434e4d818b8e16aa6bfc57d0b4535f620184869af703a409e4d79884215b42734d7787fa31426bac3fd0841359e15e8d66866f0bec1a3432d865a006419b4d738b8e16f26b8c0d5012535be17a832e9adb16a42b384e89ad719f436e4d698cf21a7c26f855f081d359e16682b89acb073c2744d638b320a9a6b0c4a9090d357e26385229abb127c1c484849ab7183c36e4d59864e139a6abc67d0d9a30ea6aac67b0821354e2be8c3a9aa3132c26480269a9f0ff4242426b84d209aa23cc49108f1353664e82e89a9711846254d498d8e30ea23cc3f508f1351e03980d1016d351624f848a9a870bcc1b483449a8300b406281ff06b6015a69fc4cd0a4534f605f83950062020a01ac035012112ce2598403090934ee0be80ef027934e607a813c9a6f05f408e4d3581d205d40ab813c9a6703040188397010503de09e814101ee12121bbc37700cd335e26a8cd69a63108c23784b49a47039c6914d2f88660482696c02301d603b41a68d2b89f213f42b94d2981620682693c4a50b79349607381851a4710f408f4d21852e0a7c68fc2ff05fa15ca68ec15b0339346e1e283469a330db41a54d1784ee0a2268ac37100c5344e1dc869a9a2300a41aa83971a1f0154686ccab0101342e1af80551a13177c33a83dc9a0f061408e4d058292064a681cc3f05cd340626384e699ff152c2de4cfd816a0fba67dc4a30b7933361268187199933e6266852899ef116c1fd8c5099eb14ec05b46258ca21892679cc7b066533c624b85b899df08e4278853699db131c2944ceb81ce17a2674c3970101339e1e2834499cb0f141f74ce381aa057c1d5809099c30bcc1974cdf804a0cc266ec1af03a53326179834c9987324402b4cbf818a0d7c37043db8d360f6a65dc179033132b61f385548c73069c11b8639040d15962e88564994b16e432d82e898f70be417b85728dcb05bc34d46e187760f6236fc25b05c11b662e385ae8daf0aac08f46d381be0fba155c59905490a8e151856b05551b460b78c7a8c47013431141df848e077a364c16b19491b060638cc88d770ee41ee46b980d632b235bc165197d1ad60358cc280af012402b40538092014a02cc04900b10156024805480b7012402d44e38aee) (ReplayFast.packedGroup 6 0x9241084f83807601927c0c46d05622eea775c0a51dd53dfe0be811e9efb2eac566821b16cd3dee4ef850f111131a60588c68849b315c1264f79808e139a674c03119d13dde17a80269eeb22840ec8a149ee70c041c64f7185520a940c1811e9dd33d8c7ac8ee89edf0b0c76944718c921af423882b69edb095c0f34f6b879e0d1a7b4c2bd059a0ba27b3c4c71abe14a40d68f569ecb0af46364f6384ee37927b0c2bf18d91b5e36b82a29bf7346c6fd85509ebf04dc2434f5d81f2301a7a6c5971e9215ca76cc1cf1c4924a64948f4c9c070b3448d48559db22152542ca8514d2380c5a64f5b855203ce07985729eb316647384f578a5214f41084f5589d213242658f5381f2009a7a8c27904f6009a7a4c27d1ea12a167a48a849ea309fc0134f4f97622a6c0f98b969db30b4416c886697f33b644e74ba98afa2fe2589cba917aa0acc5894e338afa38ca7a6c97b05b224ea76bced7142d3d2e09c848a9e9307e40f68a769e8f2a545d681f317193d162cc840704fe15ca7a1c2d912e932e665c85c291e312a44784cb99cf632e27a0c08d1ba138b616682bd1c5a0ae248fc2cd123d3cfe4e089af08a2266a5f5c2cd17d53cf63d384ab0f492a165bc8e03150924be4b782d9125d24a616882cd12513cee2508f39826e122a79bc6430dd103ae07580ed0ae53c862be8f209c3b38745bc81f715093cd625383b29e6712842424d65898e3592798c2711e5f07646154f2d89263a02733c40b090d38760fa81ff14ed23c67338e1c8ec71d8c22884550ec11d8e47884570ec53cae2ca85049e5315a42104f2785e60d22618c4ab18613c962cb850498630fe46184f1b861a3c6a344c6890da93c8e15882889e43161c2c489569e3f38242e14f1d8cce19ba78dc30b13993c663d7844f14453c5e19f846c9e2b253424889589e2716542b98e43899e390a66ac32119a93c4676380269e1f113c3ce4f0d8b0e043472f86838d06109a736c57d1cd938361618e0c9e17011c66e4ca199420f5a6d8cdb10b493c262838515116d3c1e22a84470f493c1633c84109e070c3418589c69e030b4417340a181421a542584eff855e305277ec1c111413bee13088a09df3164422f8c4a98bb171c2c98c5c9def129c6b94ef588be16b227ac1d909e90fa64dc82c312190f861f083e88bfb17f432b4ef388ba336a663ccc708813bc62548e28888b11144eb84490f1d3bbe6f784149ddb02a425e4bf997f230ea775c0b307dd3ba62028c069ba703cc09046779ba619da773c4050ae51a263448476888b111422987a49dcb16ac2d7859108c93b8e19584e69dc315a42454e0d84c2383276fcea31dbd0cbe00b8025065d3b7e4f68493141d3b762628d849daf3b5c3d94edb88a23b6622a878e9daf114c4f04ed5892228ba769c26105cd3b4624889b687030f1c1c083ac8897112c7698ed08897282c50b844b139d3b4e223845113ad3b464f08445144d35262ba8d489d9f3b3c227845713ad3b3e3c7844b0f493b360d081609c17382c2e145c189561702765c50507a20d12764ce7b05a2382a763c59709a215ca762c4ab144d3b0e5178495107d3b06289887497fb12ac511459f97fa167a75fc2f5008a0cc26e3c5751b8d3af62ca85728cb3183c32c4ebb907e126c50246238192188a622cc4505d13ae64d2849b10153ade24d87c69d6b280424d883a9d670b446044eb184c23022757ca0f092a209a756c53104ba154a755c52d0d653aa624c849110651a8635086569d4f0c346b44ea587ce385a751c491092e27e2750c4970db53256260857f19293a7e2cb82a89d3b16446254d6b8cae17f4097419f81ba067c136467f8af235aa0aac07b02a9180633f8601025d3a6e2288bee9d330f9c2a64e8b8afe3a2a335c4471445087e31a821e873f01f436e866b073d3a5e74b8827093627b274bc4970932207a415c82b093627ca4d0c9a10936201a74ac2d105d13a4e12e822c9d2303540484e8f9ad2372a746c1311af93a2e28385a09d1314ac5634e8783621382742c5190a1a22ea741c18f0f5d3a062c384ab1911334603c842105ea334273fc2d11cd12fee0108bfa87d30fa405b4e7d880a009a658ccb1187539ee2c482d10b8511e634684788d4b19f4352430386060bd427341bb837606b42744e679cce1ba273cc3231bb539de18284e69ceb05f4077813e9ce707b427a4e71880e15ca737c5131c5139b62e98c3a9cd7011c1da4e699a9a2fba733c6c70dd5392e35986c50dd531f60258c7c9c5b328c2e14d838b12360a6f4c0c71c952b1e2838de895732b1c55c4c8380d6320a66cc0c319b134b61e88d2c88531604214415185820542017c02f1c59377624f8ddc99d303046744e6582f612f2688c0c11a211aee06586ba8d7300a435c437d876e0df230ec1810c39398e0c08e309c2f129c70b4e6182ee047a2f4c0ef0bd1397e1688c428dbf061c36f4d3781de34da35ac0bb0d6936be2978dae99c700f46714c0184a2300272ec3d31cb7095405b4e59879e10b46a14e578b9e2fca2e0c5870b81395622d84209ca7142c0e0852d0d51394612581ea835706ac0f44e4f898e13a24f5c18709751fe63fc82bd0582201a480c9eb0a5e2402214c44707e610a23cdc79b092a1d1a726c5990b2e0d22441c30d0616220a725c35f07b900d606780349c9306b40e94e4787fa))) (q (ReplayFast.packedGroup 6 0x77631281dc97f33b5c5fc8edb08ae1e7280bc2891f97010c0824f4388aa284a49cc1ff03f22dc2493c93905a2249a218c431085615ca460c8c111860b644674ad7966a29640958ad695c3299c7a18934956b13047e54189833a050c0c44ab19562086410a8ab495632ac410b8ae0a02b3d246b14f5f89423d7a661c4a707590f660638cc307b1045e09381169b6702ec6d943d987220f62685c0c71a15404e2c78b698a723ee2534ca6916d22e340f78a9494d3404c0fb81f114d1404e5a681fd14ed3d1e72881b317f5387670e8f468ed71dac3b64a7383e207dc5394a8b858a0af43fe4a6394c61d5253aca75162a07dc5294a7583fa07c452a4a67859a0b444914a6390f6063c3e344bb897636dc05b4a43951629d45218a63151629d45218a66a023079c156406181b60182701c2d11c0529d654581fb03fa07c453a4a6383ea298a3fac99b058a0af43fa4cf9829e33e2477c52b11dd403e16182c50fa9249e16689269adf35bc196447b874a11ec7eb500d87f63af255cc57518111cc61f9844708211c0e55c807719da2fec38147278e4e124c3984dfd80e601dc11847298e5236bc47d4ba38b72196c7b44ab995721cf25a5c07300ee08ba55cc0af003e006c009801d157237f477c834c9573163c6e1900d0b562ae40518dc3002602ac00f81a100e600748068ba3094e33940568077169540362dd8b5a9b8702bc00f8ab9068a163c055801b1b8630dc22e83fb198e04742c78277055e0b7c153843318292ae62c780ad014601cc03b8cdb06da2ae42dd85ab16970a1c118826d0aa92ae666d80130036118405580a3034201cc00e801f17460412522cb2d024e2bd2521c1f703fe07f45a542df815a02ac16f4a4194862ae4520821514892ae610b821914cd2a0e03980771571299603c80770a51290e5218a6504362a0a805c7fd093226127e9c023081235147e98484a013263424a87fca00f202c24a89b6a00b126c3fe4ced80ee01e467650038462034c0484f1f859a3c7c7b4500189523572358c5d10d613ffe2608dbe9f43031c7d04ffd88a2284a7fdc4550f613fe62cb82ac9fef162416c82c10dc53fd6266852489eb162c27a4ff384b239442a74e93857a0b2c5f682e7040a3a4a7f8c2cb057a30227f7c0eb004d3fb66a28e450909337e00b8cde812b00f404a4feb85860b9a7ccc27905113d667ac802687a70f4c7cc4fe985b2160c6dcc50f16aa36e43754fe7860e125c7f2c52b0a263a3a7d4c3d3079634fa5aac1d91f512a2e5aa8a8b14e12d565aa81f303de2d925aacb5503f22dfa341c5870d0617127f1c04508413f8616c827105692fee2668bfa9ae30e8c01e8d709cab0fec72a49798a7234fa49cc97905b224e2189c02d05e20e541898fdf8176015a5d6c3c506952d7e5f682cb188d2bde57b8b69175a07b45c64af795ee07ec0f88b7895ef2d7c0fa8b4c95e70c2471d4ae58032018a544c02b00a92936526812d024e2bda525ca4b025a049c5794a4b9512292a523ca47025a2b92544c1291511291e5368129148d3f76014807e9fb7039408a4da59b4a08427ecc3cb090637da7ebc3cb1bed366e0a38d9a9c330d9c70c4fd5805201521bbc01506ed0ade13882b69fa7060409e4fd1830a048a1bbc0230661094606d837683cb032c0c941b3836609440f24fcf8b1e16440f580b102453dfe0778f7e9f9b0f2417d834c9f97141c27b4fc9871235127e3c0e70241096612c81ea8307060c0914fc5818a099c02b45cf8b9e38aa1ecc3b707b13bd62c88ef49f87126420a4db187e6111c6d84fc1894235ca300c60108293efe1e5838c9d2b0b1474a4691896204d430286909f7b264416c89609f77128c1da4fb9899a14127dbc38b090937362ba849b058a3732346c047159111de34684769e6b111c79a8d52986716246198c429f6b03341ec45ed809217b27d9c1b503d11bf603b807304561bf27d8c07704a202da687c359072a343a7d7c16919b13eb626385249c8f12747234ae5824e2b927d5c2ad059239b27d4c271052106c60d88e3a9f4f09c416582909f4b105c2b94f358d8a19e47084eaf8a8e08ca754c08d1e6933562518cd4995b3aa475740bf8b8e32b2017c0bf005d399e2508e669aeb12746ba4fa381ce39822aec0250ab91b4603686d09f430d5401680548c7b01b431e4eab8aee3aaa7cfc5770d653e7624986be9f37063c3064d4d9a9a1682306c49507ea104430681509f33093c6cb45d38ba616925adc07500e62d6a1d9c07300f20eca7cbc1191ed611027cac11905513d667a48f589f27132418f84e69eef0fd4209476b859a1daa0c3c18705bd2b0e6b28ac28997094c0bc817f02c1072626581c909d134a60538d289d8b3b145174ee78b323b9a766cb71155207bc5cd4ba382c203e45d14d8784ee361a738c20502620ae25fdc5390a492f6e2ca8e70974701d40134ac39586131c71285391ece14946008f8a9743285c24b8a0496b32f6c5e64ac197f6084255ccab917422b0410d8b5896b7028c0558ecc959301e47bb4ac3898e13a419b8f6695772aec5d18ac904322d8a55dcabb042a086c5614abb9576085c5ad48c185a20b344604f91859a0ada7c7cf491bc93e361e384bc97bf028c056826c97b72f6c2df8bde9f173cac60f4e678272399a6f2c4031bc93e26124824f0a493e1e6c985249f0b) (q (ReplayFast.packedGroup 6 0x4cc3444f11831e3da2753c4971d4d13fe2bc84fe9c9715d472544f5898213d2787cdef1ed1395e24c8e570e612fce0c78bf31e0f32747b44efd88a23f9a522ca4515193ba636b811c9da705a40b385d28c6b0b1c03e849b0c6a0882559c4c715632b0c191c32309cd111622289cf0f3a1134505462b80de18aa03dc07b15622aca75ec4c51d793a8e15382a904ae06d2748c48f1ae539f65908ae9024e29da73bc2af1a2d0cc602282f3066138fe13b8ee8987f30fc1484e3b880635726e7c6ad09e9370625f85591b9e14926d3ced50ada3f226caccd70a5136360b281929ab7151c2de4cf587fa0e247f64b75864613b23e9cb750fa60af43e84b7585860afc3f94aef858e0b144734adf858e0b0446e413d827a050c0c084849107220c5ba889880f701ec5588adf04362bba649cd1f068930c600b802102092dd66d38883060e222a5aec0ff01f2390a5abc04519e5220e4418da696a70d6458fcfaf192640aa58bc3bd1b192c560768e7c8d632d5435884f4961309dc575cd871e212b5e1608d5b02a12b2e01e8e90827f03a40ba813e958b0344048c03d01212af668f83489557102c2048c0695033d442b94931923e24c2539c52f0a56243212ac025042209540ed4a6f89aa3b52526ca4d14de295c0f78b1e94df07e40f68a54949b2c5c52981f31629287658c84db167d24262518d728ff71fec5cf8b7503de2aba3fdca73150207f45ab472d96a607dc53746bd981a25e2340c53d19e919ae1868e3a876b16ec1da4607831e37c22cac277098a3ba4712457b858a0af43fd44ff89323552213ce3f084e115450544c39ff62852214c0790796365210acb5d15962af410a8ac4884f38fc513439f8f663c1c3ce42bb8162079a146caa7155616fc54c424782ea066a10fca4d15ad081e163852f073d0496163852f00fa126c10f41118a623eb2085c1011b82044477e8dc1022215ec22383f31aa61b0c5fa86810216310c21382d91ec1042e08884471aa61b0c34085690b2e16546e082470b1e12a47338f5f024a042c16c820709fe0aec14684288577119c3c0810d15d5081e254810b0b7e370416c8595048e399c2cb85691ebe049408884470b1e119c3c0810d1611042e12384a10ad2121c09884850222111c6a986c30c7e370408584c30ace2ea429882bb040e07547b0828e840f3e2c73c8981092e081a15dc447175214c46a986c50c9209c415d82051f59130e4c88d610f5d091e088810b0b2a165c1238a13145619ac2558fbd1cd9091e2ca8dc118620444123903b1d45091e2b382079cee3cd2088c5950216288c7278d011152044476c89088223042c2ca8a231b8226cc168872d0b1e15ec1618e0d1da612a432b86c7039630ec2258e79065625e47338c0c821716542bd810b0d8a168428a88a90af630ec22388a0821f0a4c2128c42821737040a385750b2a15ec3248679143a3c3c7d4827105b2042c22383f31aa636ec7368ba90d7a1b0c088810f0956130c31f8291048e081c2db8730840f3f8463682070c0e04d2085cdc11f5216547878649207216546e082d904e2051c78387a51b7639b45d4810b02120f043488c6d057a26ca81cc67909220fd478384109f5316546e08f0f0cf240e44c48f151f52260281cc595131216547838d531b8240e4255898ca0730fcc36186810af6109c7b0c10d0f013c3e5058efd930a1e746b0c2d904e204342278dba943b37042ca8efd143a27b47d48c319416283c787857b1aa61b0c3408c310f39287677e86491b8215a450e844720723aac2478f61130235847514f61943a3bf481c8eab088e19246e085671f5241026b0cf6105b204c46b08e6ca08312444c68fe105b208145d4903f8a62149281cc4471aa6370415f903913023ea44c650398d861a042bd8c310f01287677e859513ee287415f8988943b165475584911f52287277ec6790b2a3bf428a88a91e2a228277ec52d0b2a3bf45058497061a3c1c6b44efd8dd61b0c29686791b8215ec78a879d1dfa2ffc2b09038a07b0b447b750398c7e15ec086829305b226126e0c5950b2e254c81e86eb0d8a19e481c8961020225346e08f15888e40d26e0c597128e40f437586c50b2a254c7d4894d088e19e44ac8f151b8140e6561903d0dd61b1433c85970b2a254c2b38e79128e40e4080894ca07b165c2b3903f207a25846ac8ac2a07b165c81e503f8b2e16544a98567129a111c6a986c50cf240e44a3903b12c240f628a885ea07739e4561503987e6111c24b840f060a0c342738960a06f232c15f89229f5316542b48fc91aba04dc7d4503587e60c3424b840e9f533ea425e503385863aaa76ac3890a51345641f8499142d2e9676a8a16811f0354047476b8ed60b4416c877c96cb00dc68a4b5d96ba2e9410c8b6496bb086c10b8b5c9a27032c6895031887a12f2817c2f3004d0a061408d8887b300b41aa83d8836b06d40f34c8581b63212816c35b0e9d140e27d85030ae5147628e8572997b32f40664c0f82d2303a815c0c3205304b402a50278bbe409633a86baa047319402d4b5f857a2d7a810c4cd0a3e141280fc361018e0ee42f6501d818e17b2667c0dd199d406e1db82f106fd40662668f4c9db7059c11d869a9b1331ec6c44ed7830a047a318c0c700ad033606683dc8487090c3184e6586d601a2002c071076e0012312c3cf1cc9) (ReplayFast.packedGroup 6 0x2d64441835b0a2a25fa451c8a3168e14544ec844713a12d1e443844711092cf628284cf19ce15321a0c3410a623c7c4ce8ba9059a41dc4be43419f563c7c1a08b3d0b2e10d413b8f80967b09dc2cb8e8c86833c7c1a085010a6209dc5d482c91ff210e469543419e3e2cf41a086c98b3a11b40ce9099166a2d1c5a182990d910d060f08341212d2cf61a08f1f0b3a3cac268846d1cba425c0ce9099168e2d0c2df8b3505362cf284cca630a2a14644ee50978e063d4a84ac86d0a2a2642844c49113193c7e78f908904ee0fec69550899e3e3eae1a08703020603f47218f25004d3e0627d85729e3f228c4ee85151111228e28c851308a2228a789c5bb0a9d3a36254843d1f5536ee1e28c92828703a40a14d838956313231ac52f0c69320607e8026988b0984653479f889e111c3cf4b5d81fe2d747929070988314c45d449db9c8641c24ebcd8716110aa607382a8938b3d6c7b84815893220ea202c4051e25204e07481048feb271440988148d9316fc59e46938212278230fce8d18d90ade84489ce821304244b587f50d2624fc15b897d1336277440b861f031e1e3a15bc7f51aa625f436286c30c92423c15b88170266276a349cbf913ad191e2548c4c8c3f09c42c182e920aa311478f8c410c8e30fc32a85070a2a0f0421286c9026619242588fe10d26187c64049d792d60b6c7c0410982020422368c9db0956275a084c93f12d625f484a899b139e051c5fc82710b062fbc6c190671e0e36ec36886c5078205a46b081090c92168c3488f90a12b0af44cd46d184e22fbc6c190671e0e36ec36286cf0782192432d8fe11f22329c11b86d0a12702342538160a11f0b645fa8c8b188612a484782b6a123311432384a9211f04c472346d181921b426e4c133092a37222a1c1b31f1515062a08543016d25ae701892b1c060b644b54afb95f62a640938b3ca11b123c2de49e38a1e278a845c3fb1e25271624a849b1389204e24988129633205c24d89c695a3291c8458b1902562b42845ca4714a527964f2896b05862342350c18f0d41403e162818f05d9200e8078803058e237a477c52d11dd422624c881681ef03dc244467f87720f5a2adc67f0ab63522843c2771925372e22a8dcaa10b02341184f1b8b063262446c5150a0e22326e5cea71b95279615f82bd11bd27564ea8f1b13c93ede6c38fb7004d420e66b85728d4b19ac3529034a10308140884f5381fe3d4a792c1e11e4941fe073811ea0fb073c6eb4f9d8a563e725b7cb6f154e07bc5cc50158582405283dcb81151a07dc5df50798afa126c64c4b2b8a16388a56ac4491c2129362dd855294932934525812d0252291c0f68a4894af295c56a812b165501ee5208abb025601ea632ca75163a29840f78b2694f707e40f68a789477023411948bf98ca05aa2e7c4470b9e126445f41b18a5613040d849e79c3615b46ae48bf888e384245ec1f914f51f8615f82c10fc1223e44788bd1476145c4f348bd8a22142c4f2488f911e22f428488bea0ef144c28c886e9af30c9c23085a90b7635e26acc5671ab136e61658db8a0eb0e4c35a4f73906612ac41744819c4a0cca1e5c48107963dca7acc5770af2286a773c59d073d109e7738f58873f109c1cf5073828e398a838c5731b0f102c204802686030c046c3506f888e22a2836c2d1058a3292835c0e7189e047a834c4d5041a1492811c12b20452c960958b24a047408c08a4c998aea326272ecc191e5527c603b8e5c8dcb01b437249cb884a05aa133c9cb13e20c2c50340c5818a07fc1338d40800b07dc1b08004a0cf2fbc5fb8e7aa0cb00dc7f7482b9056126424b8824a0c73b3c4f05061831e3c7a720c56b0ade141248cc3b11c820eb247fc8ff141214bc48c48ff8a5a14ac47f505f8a5a14ac47d4af38a12130457941bd841a13540de4c3f987e0ba2824c2050571340e1658d031e6136f68248dbd1e61191e16586468cb324dc295892c82a319640a8505d8afe143c2d0505b859a415282cc3cd0719415e0c782e8a0ab0ba464e86ea9d83082c293499d933a3b02829c20517f5267628a851913393b06760887ca0a31fcc24a8972a09f150c69f5015893204cc1fa847788ee0ada639c0ad1e9231ca622c2d118891f8e3f182cd209d31ce2cc8c732029413e16c87e480a702ec029504d8cf2389a825c2cb1949412616582b6a08f410c166900aa08b2fd46cc5043935e1264405504188aa27b2783cf071aa509160c787fc848309141208b76a0730b3473645f9856e0ad40b585f9190104f609e848a9a0b058c6824ea78a563a9a5a9c02d16a5045e0b281169fa70e147e94fcf8b263f3a55ac57f15693f7e0bd81a09f6b0eec7da4da383e6368a369c36d0da500ae1b0802a9fab02ec7ea4fdb80523f7a6a7c49d1a9d2b160ad8ac4827f055c09f414582fa05122aec01f0ab93d6e13f8f5a9f230af47c84381893e0e02763c27d1d8d3a662e38e989d0b144c74246d3878a1b4a72dc5230a520f4472d4f1d86ce3392624c0431891341605e8d0482d705ac7ed43bd877a0e441be8f1d0d813f7610b8fdc9ff706b4617402b805607f43184fed8ace15bc55e425784ae07aa63bc2f318ed3f9e2c8845d0b5137866f085691a953ea6321829096ab162c5aa4f6199920de2350ce530d4232a27afc1e103791636138858c9aab15e46aa4689892a)))) (q (q (ReplayFast.packedGroup 6 0x2c1a31dcbdd17ae0d8454f41f3917a18ec53681f316c522f65be88bd16a142ae0228f930665324e0228332978f2f1c5994c61817a318254ac2c107f12a4668f8c211925065e0618196951f2a4454a836106a62a3a54aca9506aa2f12514ca29095628ca226c7b3089a289a456c10d115942a60398079075d2f1e1aa8b2e9783010c0d14a91978e2a441ad8bc089bf0c3426f4e8d9d1a280a853c493093620ca3ebc7d70936124c3ec47d78fae125447c4f819f02268c24a8804935b260c24d87fe8f871f1424887c2900f201c24a89aca14b1254249881ea1471f1c24a88aea1433c147a4509f934a0c344d7509d8f1211544d747e5925a126c3f24e839f9a0eb2461ce8311853a062d086c71d01137e34f867909be157c2095095893242527c0c49b092620221a0cf81057a0d0284dca13092228aa393cc370e4d42667b78910a12f125c47d46239da6188a84ac49110113e067c088e6a10f010c7245017833a2ce26ebc59d0562375a303c2c50c0d2b2670b8ac91e813f7e0288a8c9fbb070443d4fd3857a0b0c46948e191c20afc4b64f5986723d4239fc73f1eab03fc7aa4e83858a0b0c3e74dbd831e1e526dcc83b1d0626f2687c0bb1a1d223e15e8dbc8fa71f4c447457f8afe36e2792c0bb1fb9065606581949e2f1344792417f82fe0502782c49f1fa53b6e06f8fde8b0f15d47ac410f8b0e043a740c5770d7d1ac62c586b0840f126c1034d1384ee405a687c0311a1d1a460b7869099eb127c67a496f81923b6a471c1691a2506560b481948ebb0b0c15e875c8efb1df447182bf12dd1df616182bd11a91d0e3be82c5057a1d0a461c7e5058e230a3bec74505821df2658c80b058225d261dc3f31e09306660c8805058e238260cc2c3058a1f5a533ca6712da0b044024a67858a0af43fb49e99e2e3062497cfbd0a5a23023f4ca67125d1e463c8849909221faa3c8c94b092a1fa2344c2d90b19182e30587ff058a25da305c2bd05822032114c791089e27a2049c22901250fe61fc84ab0d11055661d8cb10d8a09743058155046539b6740849b1cd92dd65ba894ca0ef252424d87eea0df0b046e450658b02160c4aa4fef8eee0b443c54fe395ea04ac5464fab8ae215ac6fa8e409e530db42828e191e513e5e0e38f529ebb141c4934b75888e254a4f1c2b120f920a61b484409043208441449978ade09e413d8ee292ff2dd419184c91eb923a6474886f0a0e21c2474c5150a1e265a451c97f140120a645188289047208c65247dd8fba23a4406480f93c6141c28a887e8fbf3e5c3ef82c3101d3e5e16282c711d53d0e7a187ae9f27008c00c81049f030afc4ba4f7b928e125c4a6455d8aba22823afc2bf0ebd3c7e14480ff1ea13bb63f6849b128d26864d08499092e2012719ce3312993b5e75b88969043126424b882097932624227878092872f244a1849b0fd12f2624c84970fcd1f065e484990f81205640a8a129d97210424d8a069d8f126c41e4e8d892628b2742c31f04f22d1a740c83509262082474c2c711d139b624a89fa9c7f21542e14e3389321fb26fccd8702763512084c59d021133860738ed699a3240c248890a849736b41254c4181d604125f1c0850761219e3de8867026621e259ec40716792f86501849714292f26448849b0f851f0624b87c09733039c156424b83ce092c1164b59a0de22825a1c4c71e890c6e41189be800b001472781cf0636131c3818e3f1c9e3f347b3453b8a7637da18ec50f13250c6e002831d0e06376c712831b180e13142cb80ea967b16647cb4823907a063c3d844018fbe14bc411431d863a10047bd4aef850e13b21c0c381097914361f583e3016d100628c850d116d0c7600287030b2e376c71284c5008e2bbc18e8f931d960784200431d800a376c7128aa715de0c740024aef800a389426287031c7d2a9e0238ce0863b376c7128047098a165c381831d1d9607847f7479f8f3e288a3eec2c3058a1f724f7c2cd1d01278e4e1850f10f9074e012801903a5228e24d89ee800b001478488a3116926765fe8a2a92ff125c50948a38a1e28d2446c4c30a1e141c7a187568fa73a144468e8513c6222a364c3fd093a04f4074848a8abb125c44b44cf814a3bb2231c5390a990a366208550800b14e400284630e06165c14681e106762d1a23ec329006e0de2200c4011e99118e2ce846308ce11f426781e109f600142cb8703067603ac8328027008a0de2267c59716d111f600285970e060f9c13b84cd17f614e44bc8b690d7a15cc792847d20e230040e68cff099d14fe57787d2899f00f41194463867e00121a0c2c311b10b4e00c855c800b0d0400283cf05a500161a08ecf0b3a11ac00284630a6238cc4bf83fd1c8e353c24e8ec71fc63342231c00504ee165c14681e10e06140c16ac10308010b4e2cb9086851b1c0c28284d1099e2d1a002c0050682165c29f9086800b0d0400284a91146267481c9094800b26742ce834108c6228c2cb8d530d9e196c00285bb1e26153459e825d01c21b246538067094e1284146897f05322f22002c341114609dc2cb800503c21b243818d1f1ea500164ce859d0682118c451859709de141460f8e3d0ada133c242908719ce25fc6fc8be31cda2e645f08aa71686032c16a82d300092d1e0818c8093b312f44e8c181091525fe36885190a2622d2146c28d065a) (q (ReplayFast.packedGroup 6 0x250c4d08f6f0fae187c46a444b84f638a425486eb0d860b6c29f82b116ce07043eb8e471a762bd4225908f0fca1d6c3e790550252181a225c8d309361f421fcce6d135a208484790768487090c29f83f91c961464084833f0aad090e12185190a2a13aa121c92f0a7e417c37586cf0cb60a4c22581d78dd61b0c31f86c50c92332c71483c10afa3fa41388fe1052208140eb8bfb092a090a1fcc53f0aea0fe472585b90a321454287865b02123ef419f880f1ede245a1fcc53f125e417c1fc851909d7143c084833f122e12562978a0687f315f42ba86eb1c521b1436186cf0cb60a4c1fc844b8cb23dbc46643f997ea1924138908f1fc227ec1028dc108e10a4e4c1852f11b509e676b88550afa14fc2ba842307f209e460186e31b8e16e436a84a90cb61744327844b092a217c083c4430a62108c13882910526075427881070bf2397422a88a4892b21542be853f10be31b4138908f05220a4c43384f10bf204a47b4444b90de23a4289833f021109e682f827887f315f43758c990d8a09e4755852b108d09ee29f88c10fc624742978970812b025413d83f91e461f842c388ff10561b7433e844b0ade1f842c388ff10561b7433e85b90c9e174479084950ef60b647f086e3089f081481f444b9002261c4c58dc50f050fe613d809511fe1f841fc8577146d0fe675d86d5132a0fe4847896484f7025413d8f2305b60ac44948997089509ee791856f1d0a13aa13cc8510a5e226210ccc991a923c6428a844e812b375c791827b04f215bc2b5821916a202545fd81b32041086629f8dd70afa3c8c13c8fff0d7a2e6c82f88490432208a0fec72d03fa07c453e46899932155e4468dc6892b1e8c506868912a111de802898087f312541fc884310721fc441888250aee0b6479643f99e4211dc2bb86d50c7e155c4ab83f912bd155e13882d91b921eb41494477920a25a45198a290aae0b640998476843315f4490891f1a91025616d80950242041461882b1006e07a410c892916ce2e045468af503de1d6210cc1e905620b6c29f8a4f16ce2e045668a8d03de1d347be82191f0a2e9a527c92f17ae2f9210ac0f904ee071c7a98d8906023aa2057c0ab00ee028c05680af1bd6017c10a49d580ee085638180730429212e61881e690933b5c75a8a4f03821f5a37eccd700ee282210ac21514861bf23a6c8490f6e212c3a68e5710a511065f88e750881113e22788b8812727545e1403f807e024a798c6b30c823cc2831c4550f013e963e382c110d927fe15e82c50f75125624a88390926209224ac49b092a27fa18ccc37063235d27cccc3104213ce60e08b7c8ef7255c3f88dc50ef53cce0f481ab1f3106c618681b09dc70a240e38b46973722d44b089bd146a15fc4c84ae783963b8a227c8a9089e1d52538cb9b16e23b340f68c9717651f0e58e8ae7024e29c224cc7c3092a126444f4b5996b222e2771cd511dc5223e099888e949f3aec5278eb49c87285c1868a049ba3040c8454a219c863e923d6ca21021a1eb26a2c4a71b0e0e146a28f331e7205647c68dd0a0af415c4e04ad7892a2b5a12dc3cf1ec1061e12d8186936315e44d849d593e6275282bc2c5057a2002828c5250a4e134c1c6431f863e2d1a80ec03d0209061e3108187090d400e61b8fff8d922d1a7f1c55916f923563e8849911a93f4e7b28f1f17d93eee24b89849f53063c3ed4be58fc6392c4b88be519ea24827cbc65b20ad3d7629585b89eaf19647f089770a5625b278fc2050262369a411c5751932141c41189be9d9f2f6c41f49fb94e627ea526c5771ffd250652683ac9037267c4a0906d10353a361908fba9d0f0af435985b90caa193c7494cc589522b6629889e6949f3254746497b92f604b40948a4e92f7296c0958ad8923f24a43b5844f123d173e3f187e9123e173c494431986322d1a490c7e3092a248416882d920a125c683c891c8b3f25ec4b844698616249c494876b1f7a24bc711857d08ae167a225c46908952c16266904f1b2214a23fbd08f0d851dfe3fb818f0efd286e847896c923b247416c82d112d9247648e82cd125927262368bf917a925ee15f82c312f525c646e82bd11d909562698255160908c6118815f0b7923867e988e0926316242e18fa90dd1247e49882d9123e25c247ac9dd1ffa28da477c8ef139214bc47a4a09a00608b24f9c9f31412286a5f2c7e309321fa2403d095100d2826183830b141127ce184830b13e52f767f18bba97b7063c4e04bd982522bd25ebcfbd1eba24a2225c44b17752f1e5e68a9906b62f525a2cf5104aa2d125bec5771d0d2d8e5e38a5896a33d5c29146c987161b225a2c56f160a3d42583c45504511e6e3cd849909221d22532ca65084d2c161c3852895bf113c4fb4a9d9f2e3c7a4ccc62916011f863f08adf100124164218a33133241bc4b4463b820211b21abc9050c760d8c1ab835d15392b3e5678a50960313342024aa5899a150a202cbdb080a009a520c4cd2019241631d890506b20d44552490595420d7c5ec4769842a0d8c52047638ec6241422987689547008c199463b8c762a8c1a9835515512a8e551835b17c90cb625284a7065922b6080846490cb3bac66245438a7225e42a18bfa8eb31d644568864959f2c141aa8b00889b418c767844c953f2e240958ae894db40742f680bb159d22f65a28aa9024e) (ReplayFast.packedGroup 6 0x30b424f8389060a0b742be85a10d862fd448c80a5027a113c0c882dd208603dc56387df0ab103de0c88389093e135c07b413d83220e2424f84d7118638cc07b8558811f06441c48979011e30e4042813c897726fc249c97510f62b845aa413d83223c141a4408f832215f4249808f092606442be85a10d862fd4227849303220e244bc88eb108a3fa4467408f871225e42d086c50d3e14b4259808f0b421b3c32d82d11ede22da047c389093e2b1c1828c2d1bba023c00b801516a215b409e44b390f6394c4df449383220e244bc8489919615f42d086c50d3e217c729896288073f4c70d864f0a621c0210cc2191c5215b480040858712127c6db8403096636d46ae818109120ec404284bb0d023b02244c5451d821432227ce7b198a397a07bc92f1de203da1f0c4cd093e0bb41c48f05209e34fc76a820d004e12242a083e117c50e0632e8c6e84333b5410c820d1b0d0bb604583251bb90b761c483fd19ee0c846a78fc903020e02149c3fd0433386c6ae853111e1082e37586c50c920b742278fe0832306441058515112d082e0aa81bf032215f448e86eb0d8a1b0c3248bf504162ffc2b08dc1040a299c15a84770ef5082e37586cf0cb61b1432484d70322247466585311c520f042da820b09de3fd41028f5720aa0b9c0b480c9047a14dc32887250e4617ca105c6eb0d961abc0c88897128e280c0ec8ab483af328469941918a56075c28385151f4a06420ebc1d7041616740ce82b10e860b6c6588ae1057a0914596420b82aa06fc295877b214e3bb437586c3211e40120ebc52b02aa06fc74b877b0afa1684362869f09ca0c343fc41559c9e052c50080959c9e052c0aa81d71d6a0fe40a58e4f03ae3ad40aa809520ca167410c41d79c9e052c3054155812a14bc0a58e4f0b6626f42da857d03ae3c646dc8f0702aa1ffa0ebc14b0eb1041e1bd82050a510256249814b1c9e075c04a82770416379c75a82ed020d082e0a58e4f1042025400286c8820f00143ee8e4a812b052c72780951d6a041a04ac59d05b6393c0a58fbd012a1c345ef8a82820f393c0a5860b1f7a2ae412e8233045a00d40d98e4b1486041a0ebc4930296393c10583fb03ae3d8c6dc829305db040c07e86fc852700142da8e4f0525075e727814b092616d410582ed1f7a0b6c0eb87050eb6194c5fa86570c861954324857d0dee170c298906920061af44748c6d1f4e04cc2788a308e0b1f2428c850f10320cfc42042ed8b3a36bc04a420b8b6a124c0a58e4f0e4e00142cc82770e0a36e47a18c311be2169416486cf0cb60bb412e8233045a00f410581051332079c5cc4293a0b60a4a393c5b50926052c72787051f7a0b6c0eb87270eb70b9c12e88b5046607ec0ff803514d51c9e2ce86570d8e354c47a833f1119075e727814b0b6a264445a81d712c11c160a58e4f0fa11c063768e7a8def052c72789608d93182c72544939c9e26f40a5c14b151632c40a54413861a104a0a5c4930d92052c0028e4b1d7211dc82d8dbd103d1b2636486f7029609dc249905f020603f437e8de7134a1e544c08bf313ed1bde74b814b000a392c3648e97092627b42be875b134a417c6de81548d93207c249c14b000a124c37b90a709361d2c37586cf0cb63b5c3938eb908ee1b24166905b188a332c7d48531020641a464046f78a56052c0028e971c95124e0a5852b07f30014725427989361dea0a5c14b151632c40a5c4930a2a1c0438282790ee2160c2d086c50d9e192432d82d10dee0ba40a583f88ee31f9c37586cf123a3e5c3b842798e0a1c0424985150dd6392c367865b128e0b4413c82e88eff11bc60642798a2a1bac367865b0d8a192472782791d261dfa382c7010926145449686eb0e0a1b0c4d08a1b1f011c16380892d0926145472786eb1c961b14324896d1eae0b747f482050a623fd44d447018e0a126c38084930a2a3bb42c185a10d8a1b3c324865b0def0b447b786f71d261ff237bc59d0dee0252380c4930a2a1c042c18705093626847c085a10d86423c3f94705892614ac28a8e4a8e0314ac24985150fca392a249c8970a56124c28381919d6e21ec42f87c70dfe1c040c8449389d61f0424d84930f721f142c187bb0fee1682275c52b1c9506462ba906d05a230240c6819109d6300c11e83c10e0915662ba8e810ab236fa3ebc7ed0582248a3e8ca010a5e2442184c30913a513d628584f48913005424447cf80462cf213ec4d104f91cfe0e7873e8f5b35646bc47a39e563ca20a8c2c102a11e0e0658c0e891302ac6fc40af89123eda009c013015d1dee7f18c988eb711543ca47599c9e24423a6c30d09c909ee4668fe911b509e62da827b04f1122603a807909111cb661b83fd1e9919662cc8119080e331a30fc1191d4514ee26385290a763eb22fcc0b518a5155e0f082ac84fb09f47af44eb8aea15f4371422984522c1c2238792892b263471a8984889704cc15c43f9928e26947b2898084870fc47b14095812a375c121427b8a5614b446988c71fc23fa41028bfb11f909e637586c30afa1f741fc8c990526075c466852f1291075e16c81d6820f15d42dc864f0ba21b546e3857d10de21843e48dc905b23fdc4588c03211e12a4083424384f2090c13d85190a2a143c084833f1d9509ee13c8243091e14fc375827b0d8a1b0c3678e290c92196c25483f90896))) (q (ReplayFast.packedGroup 6 0x1eec3dc87f3051a2f546f1803718fe04a43df80a301522bf46cf8297053e039c841428d8f721f7c1ea88b90886097414647f3800a22e23e8c1ed0fa11dc63b88b9688cb11945a747e7850e1eea3f2cc7b18911f7e64b8c8f0f821eec3dc87df053e0a745bd8c7f01ce41ac05184391a422ec46248005117207c45b047df975e04a457847d183ea2db23e0c7bb0f720ac23ddcc8f191a2eec0948af51bc6313c633906b18fe166405380a901b2036c5dc834f067e10f46cf81b50f751ee63dc8c8f0f82378c77a906a8f772eac5668b81177a01ac3dd47c197b22eea3dfcbd5067e04a48358afc8f77013411c878288cb2dac2328129053a2b8a3b8cbd50ee204a414e8afc88cb11945b547b98316323c3c2c78518fe325c06d85c70aa91e16157822b1d3a3f1a3b8cbd5025a04a454d862f15f91dbe1618eb08eb301cc03c83b08ea700143bd432b8656421a3a7c12902562982195c74f00ee06b468080f906551d4682f87d08e9f2b0c8434737898e0c8a368c5791d410e762bb852f0d3e18cc3598dd5073a0882350c75508aa22822d3c4cd1f0d1196094812d15c618bc535432d8b2216b215bc5c71dc90a0e1db83910d81048e0908123002a029402f422b92f62bea0f9ca4903e507f66dd835682bf057c45681fc82bf057c1588dc305060ac40af858f03fa119407e8103144107f61588cdb02bf0a1c71e82b102be169c1418abc82bf2eb40af81e99e4e0d5a0afc1fd0562171c0f485bd0ea23f1c6f186a11dee0cb4250815f088a119425a86d104562dbc15b46a19bc607f43a890ab0eb107f615885c70b7a107c3a882b10b8e07a42de849d0da212d4252819d19f6378c0818a0903661d4c53181fd16e62ab40f78b9c83d33c9c15881e90ea222b44798465121223bc58c876f1336277440b89df0d421e3a0f4c1e90202378c3a88758856f22143a78859110e220c086844915fd07a63a882b11f8e378c4798737186207a422282b70ee2222c296876e8ee306747668a751b72142c4ef4737921235d447787f5096a1b440ce876f0e6e1d4a3b7c88b0f7e216443a8a630aee41b23acc44508ca1d62115c1b31ca208aa3b0c01515451bde37b887c8eb7217c08688a88eb30b6c4b58bd5179a2dac6d58a988e6f36e439b81c1148d1d4e5a08b1b14be36ac5a447519e4e2bba39bc7610ede38343c24735814a34e2393c0a719f91c6e40b818f13351c661a5834901522b922e9c5690ba51bf60028cca8553098431a423f84ee164c15480fd0dfa345a0d3c1a7047e18aa30fc5991e92187c01346818b321a02389cfcd1a9d1c367f68f2709cd18e67a98d450c711c1607e8dd089cb165c27242bb8b2e2fec6008b68855309dc15d82a9038e345a380c8a1092222ba37bc877061621d215dc2770dee0aea37ecf7118b6316415380b1023d1bde13b8d1701fe03e442b8f70857730c4154c2bb1eda0aa47b842bb854e0a9415d907e8d931d4418687528d0309fc7ca4639896a3b145f345d38ada15c44e241b18aee125c0d84085810a30e22e7d09712050c2626b8267061a0c222accd5d1c363b547e484cf030227c22a0d0a7214a27e2272ce9f01ce3dc225dced1135d12ce10680ae86030c044bc449381f22b22244c497135d09262b884268113023c04484a70b3a09246028cff0a8a2d2c0ed84688493023c044859d1e820e1c03c846884332a943e9408989ae1674047808907ce042428982b102022a9410c40898112023c2538f09099a2fec29c85511c3631a41248caf186a2b040b0444b870e0c5c66140898b3a023c37586c50d3e129c26b82db05622d6c22581bf011239245fd8bbf124e24bc354446985622a72044c4a7011239aa225cf2301fe2d1210cc4d705b62efc23487e8815f128473380ae841741043ca41b7a0c6261209ec52d1e7103de62a8cc50ba5023e047859d03223c242668543099a14e41f385511f1206dc5fd408f811e03dc27784cd17f6081409e8a8b196106de1f385511f56086209ec6eb0d9e196c3618bf50d8a19242be813d197206dc1688e5f1e022fb417481690782032411e85370ca21c6c38c85f2836f1bac362864915c225643f6844b124504f649a820b12e903de07b857d0b421b0c31f8a8b091103de2be85a10d9e196c361863f17ea1b14324819101ee084c04781b7069e0f9c244849305a239ec78082e90a6204f472f8169019239ec11e83c10afa0b6c25987370a6e194439a85f28967032473d823d1cbe0b44259886d0e321c6c0ec87831725124e1f3834f0afa258c2d086cf0cb61b0c5fa82db197214cc29a8ae105ce38a417480c912b21fb43898715124612ac0c78783026631f45888e7515f1122625d8934836f15f42d086c317ea06440db8cb90a62076c2be85a10d9e196c57082e704ba37ea0dbc935137e1b0c31f849281ef16740c880f707ce06dc29c8bfb0366154472082199b263c8a0dbc53f0afa1684367865b0d8618fc3628649011e086424482d11e020ba40db80c912260b4446c84b397da3e9c5aa8638843315f42d086c5200e3aac47340f7954a03da0dbd03304c2428a07bc53f091215f42d086c50d3e03dc367865b0d862fd40c88e7b1e0214c412e81db1bf504f60f48dad036e149207bc4b311cd023e2ce8191093e0e246db8979011e0f9c16e8c2d060a0c9407b8c39010a173c10c40f78322) (q (ReplayFast.packedGroup 6 0x3845bc80db14ee012406a8abf01be2c841e08169190632446a08b8c80ff08045c180e116f208f406d8a770092035455f802900d6037c59080b906b240ac2ea807f17160f040b4869a80ff02e407080db01aa2afc06f8b2104022e0c53b802906b240ac0c685d70bc204b45bc80ef161a05246878f2500fe2e145bb8213008614842738e4881df175c2f085d504022e0c0708b79047a036c53b804901aa2afc014806b01be2c8405c828d12de1a6c5c0816515d203bc1958395170a120c0a2432b9b360202146c3bf170a120c612426581d631220c6c5dd0b96175c2f08c9116f208f453b8049150a2d340178cd304360e540a3814904ca2e14586818d01d2320c73183c11715083e6d18b7884030d9c05482f3184612e42988fb88273319c73e41378cda37a2031c201026e04e4107813700c616dc25d871921360b2c2c4870104c209565af90811c15083e1078137051608040448e911749083e09b8201027304e41c485b705b21d1429889e70a4e12a41028c4319463f8209cc1370402018c4ba886d207a38242274137841e04e409b8201091e35cc81d896501122582107c13700c6248c10782cd091e217c1308d7312ca417464e8fea841f04dc49a413992c604de1468c5d0d1a08040318213026e00142478139117228dc28582bb147104de100868d091e04dc09ccdb712fe2b0a09bc385091e36dc03185b7026e26f44c88a3704c20b347a185cc826f1a341008063042609540e0832b026e04e41c480ff1ea605646ca820f0a1a38ba195c2010712018c109868d091e369c6da832b08ce0e7c5b84385840222e4436887b059a18743b8428d98ba1c041468ba50dd61b3c32d84bb00c6311438c428d800a31745d24201891215747488ba100c609841008f7b000a1bac367865b194e1d1a100ce91174212242ae806304c2084c34685b71e02195c36386eb20ba14545f088a30aae3892043c2011ca5018e748840300c61d1c24483b1059a3b7c5d0868d0b6e1bac7148ccb0d9e12a4298865b20d20b9c057825d010e073411940639d22100c3dc849301121a3424785b7174a270439e8965132a24a413885bd01f222e416d8639039a071c0138ac91b0e0e142a583e707c60fac79d8dd91f62018c14644939d22100c24985b28c73421451d820504ba311c15a45b38e7a2e943dc868d011a0ec46ee83050b661a9c32d868d174a26541c48f4113820ec4653825d1bb228ec021808507ce2fe4236820d0c7116ce5d283890b66388c4bc8a3889273a4420187b90d1a02342d9849309760e246ee8979060a2b1c4df44939d22100c3dc868d0762123c2d987bb0e321c7407c886d036e02142338493037e07340e38c9513ae264a3ddce91080616dc34683b10b9d124e2de808d210a28ec7578cff14e203fc2498f171b59173e375905b059a1b14367818b0c92196c84985cf05cd1ee6346873f076216dc4de8a3713223d0c375905b059a1b140c585cd0c92424c2e7c25d026241246ec43b18d1a0ec439f8a370d1a0ec45d08ba50e06123c2e785bd04ee03e445c850b1472165c3dc81cd038e276a3dcc59704ee02347578b5c8b9f0ec4346873f0e0622e4285851714721a4c19d84688b8b361c7a5802687631a3424780050b8a12ec244873f011a0e244de83b10a260f9c34945c5800a1a342e28edf0e7e022484d45c58d1a17142e7873f1145173e2e285150ab91716002868d0e7e02244b0844f13221b9c3248fd288073a4448a8cd10b9e236447382cd0b8a12a420188cb15b21bf2201cd5d0ada100a2e2ce91122a15f466885cf11b2239c16685c50dce19243b88fd311951dc60028e28827304e42058fc8891312244d247479f762602259c233045a021c2594719a1122612346c68d0e3220540478e911a291d162c485b705b2170c37386491fc23c7c63647198d1a38cc74b8cad2086131c201900a8d1b32b474b848f1ae6345400286eb0d862fd480590472086313430eccc50df90aae7a482aa8b372acc29d8d008aaf0cac5fd447f925202247de446589063efa231c34f0e323c9c1a48bad0046048456743cd8c26181430a85f701ca05ac6988134871b0cac274431f8b120a4479b8c42860737140c78f0e853f0abc0af41bb8b1e31740dd426d8b1e06ee2e3815f0b5504ee2b885690aad00fe0dd8303007e0e346808e4f016a02a41e6853b1c0e154201fc26d02760c0c0dd803f0aa2146c29c807909d2139c02385550b8e16ec5558a81090e10ec2cd426d837600fc2a8851b09d2139c02383030a7201e47c78fcc849f266c166897c827706ec01f85510606146c30e8079049e399c09d8d7a849f301c274403f9c9e364c01f847f1ab63eb201fc4c709d2073c0dd829f0a8e0c0c2318da91c2a3814846824f0a6200fc12e826d186a036423280e7050e0a8c18f8ae1161d0c7e29f87e3148a1d143a38579063d119603c8c068803047c7c7811c863f0b9c6048653208a100214fc4c71f0d06ee14f8d0105ea0f0c2638e4f1bee35bc1fe81bb1c8e308c2b981af01ea1a320ddcd01098e0a7c6b7847b1c42340403c84c70a4a06ec18f429f86ce340214bc0c300b50a367a781f7851a07fc0fb8b7a851b2a1c0fa8a7883f71f7c3dd828d03f6378c3f387d106e21dc20fdc7df051a07d40fd87bb1bc60a1c1b88464851b321414687c10f721fcc5e9428d8f82) (ReplayFast.packedGroup 6 0x29dc03f8fd5052e2afc0698e1c8077014c5c38001087a2ba472c8b8907762e3c5c6842300fe00ec53b8a9f022e17ec3438459000a1b7a000c001085a2e22000c0010056110c01d8a77026e04b454f8b21054224ca01dc02b014600ec1798f4905c504de000802b14ee04dc57482a105c504de0298b87022e05b42fd4117826e2c842118c75022d04de211807f015202940538d47157e3f542ea85f5026e2ba40b58621161904de01582a101e2341a000c0a9014e028c5c08001157e04dc59080d71b2e2de411d814102e205320a0ca77005201ac015807f017217b41428a84826f2e0409b8a77028205966318b88828304dc53b80d916f20b9411d816700022afc0a08129029b10f4574414180d61bbc630413782ce000455f806b084601fc05c8049005210b45c4812d028240ac2ea85db0bea1a6c30b82cf1a0a33646ce8b0d028e34ec574400180fe014c5c380b9019e034c0688a7716f22c841728167085a2e240a08001026d050609685d9205500ae0298b87005606340a083bb076e2e3c5c28435087637b20a0c14d157e06bc5c4814114ee0344590812d00a62e1c6858003031a108c0a68abf01a22c84069814114ee06bc5c4802b00fe02e421e8ae91c3a05948114137809225bc09b416d8cea37a20a6c14d014602a401580a704022c846cb8b79028229dc0d78b8900fe014c5c3816d1faa36cc2ef82170cea2ddc65f8b8f0a3e05fc1db8b8482db00ac0a08a77035e02946918a9e829b028c054802b014e08045908d9716f2050453b806b009212a403f8053170e02e451f838f07260e641cd8397170a2e0c17a8fd708ca2c341048b8f077608f41078fd50baa199434d853702da1614644821d029a1ae2107c14114ee06bc0518a9f008a0a340738cd684130e3c0158053170e0e4c5c2839717060bd42328b0d1fae0f2c23d80a30152029c1008b211b2e2de40a08a7700fe147c5bb8237042e083c10481450c590a3605280a3008a039c200420f8566061c5c04201828229dc01481af171200ac03f8053170e40ac09685d70bb6177c2f086170cea3414586828d170608041c78393041d080603f8053170e02e4052808107ae0edc100428d828229dc0d78b89005201fc81585df0cea175c2f08053170e00ac0528ce9050608020a0c02b00fe014c5c380b9014a033c06b8abf16420a345c1839706ba051c0a48b0d065605045c2846f076e0e041be435d819e2afc0298b87051a2e0c1cb807f017233a42f3867507bd0a3606c802b00a602a4179836b1ed60d1421a8d2b0aa10996586820f9fb22e120d7c02b085a0636267802a82ff01fc0298b870172362c066414599220332050c2370f05012e2118f7e80572e2c025802b170a00bc55f80d3014100be5c5804b00562e140178a7701b202860508b78805f00ac5c280a116f2037401740a1847a08dc5c7851f16ed00be0298b87077201fc05c8d09005d011e0a48b0c805f2c84014804f00fe0294017402b80a62e1c1dc807f014a0284338866f1922199c2f0802b16f2034c06e80d9157e2c8453b8029005f3f548158144805701fc0298b87047608f411b8b81171e2ddc0158abf072600bc5a681ad02fe2e0c02380cd031a29da0bfc37d19d211bc239814702fe2c320c6c0a901460bcc1b58027068e308c27c80ea819b368c7ed402b96ee014c5c380cf14ee2e340158b4d044e3fea050c07f00a62e1c05c83d707262afc06980cd16f1012e0298b8717160ee40048abf019e03440258a7700922c840298b87077201fc05c866d00ba1b940968e7d161a17a45c4405d809219c43368c9111c6000402a404b80fe014c5c380b907b900260298b8717160ee403f80b9015201ac0048ae9009605cc34d85f30cda1a641eb838f072e0e4c5c18b85181a11bc2588057884610946a18b888013014c5c38b8b077201fc05c80a9014e028c0048b2101ae333c53b8b790052017465e805680bb083c53b400980d6014c5c38b8b0772017421180a10cba238c004818d170a0e4c1bf418d809229dc60f8fcd06e2048c5c68c15000a1ce2050c07f00a62e1c05c80a90baa19b41eb839707262e0c5c28d43183e2e241b58a77005240a202ecb8b02d201ac0298b87077201fc05c805d0d360284336846f07ae0e3c1c9818c80bb01fc051804914ee0364390805d0dfe1cac57b833f067210fc21c81af0c3e18ba03fc053170e01fc5c4835d171908061958b8480ff0d3c0298b870152028c5c6836106a629dc5c180d9019e035c01d82f31a8639645bc8abf16420d1c211843308562e2c0b48ae90096080411e8b8f09f23d3403f420180a62e1c1dc806b01720f6c050838f072611bc0c6cc0d170901fe11d82e31701014e07080d501b62de455f8a77031a01fc6d1805280ff01fc5c780db14ee028c100834f051a2e241b1841d09720bcc70c804509fa13e4240842b04c90d8e5c1835986b62e32146c3631719080614682008657051c0a48b0d01d238c2146c5d70bc201fc5c780db14ee037c59080d5157e03845bc8e1d0a3e2ddc792814714c508062eb85e101b629dc06a8abf01c22de45c2820106ce38745c183951a7a0c4c0178213042e135c5a6908716ed080606d8a7701c22de46d18888831b036c53b80df1642029409681459cfa33ac5c440ef9cfa10bc670407f80fe2e240778b8b085a133a077c2011706))))) (q (q (q (ReplayFast.packedGroup 6 0x17542eb85df0c06197c33a8053072e0e4455f8b85158a00f40488c0d05f63f34590814702b203ec2379019161a391c68381630075014e0048799062a1b842838b8f0a721e5a015c41d1706003c5c3840d001200045b28c1f14ee2e141aa802d1f420e441788e0f0bad003e000800f19ca014c03a8b85013600ac6ba804a81370d3c5c182f1081a002472a8ce3157e00c41ca83110cc2177c7ea8054805701d420b841b08b6012c0158d4e80eb003c00083c307de01d41b68b888097002425a804a80eb003c02984431aea3032029c00f00023c72015c9d11f19003e1c7802b1642014c00783a112f212e2007cb830c8a35d42b4857107f603b42e9812115d236ec007805586de29da007c34f17120e3c206802d205617542eb85f50cbe0c4400786b7084a12d45c54053881a094420e8a7717060d64061836d005a002402a85d50bae17d432f831105de003c1e28345084610cc35b8ae8805700ac1b68cf7001235dc60b804b9e7a2e2a015c4a3001200ac1d08b851db610642428b8b027e2c3423987a68057018453b8009170633fc5c68e1d205900260048b2100a629dc01580010bde2a7a015c0091642067403a8009164200ac5c3805314ee2e34025835b17061b4c253841d1ae611b2025c14700122c840158b8700962afc0298a77005202ec369838f094e02042f18c91019a33fc5bc407580560db45c3405380123044590404b80123474590402b8056323401580091642056c0008c13005600245908c5f0426056c53b804b170600b4063804900022ba46058b8b171a0ee40b9819b02ea05e45868b8100da014c5bc8e1d047618da029cc87044a29a4120901e809700ac0048b2100020bcc0ad8c5f033605dc54f8369083a41f4649402b80562e0c029804b015602cc03a8a77153e011420e82f306d2350c6498c23068e10ac2628a8080ff05746ad40758056015e5c180011cc9012e025800919362c82029c00916423e8c0048b2102ee319c0158b83009600245908b8d0e06014c17b82f91ec5014e0228c6b0555012e000802b1706399453b804b06c22e32025c053028e2afc000802b1706399453b802916f2012c5a68a8519a632ac318404b80a6051c55f800100562e0c7328a7716f2012c5c2807905ea03342eb85e11e4a015c5bb404b80a6051c55f800100562e0c7328a7700520e4c1db804a80af06b47a9405380120674590404b8182015a015c00100560d3c1aa806714ed00ae55f8397060a0f540048b210056012c635805280970024590804b072e030403a821303ad01d60048b2100960e5c0608075028e036203ac009033e2c82029cb8100ea01dc03c8b0d16ee0ebc1598716805700ac53b8b79157e05141cb85e30cd219c435a8fb5042e2e3c5bb851f20362e12025c3bb07722e3c1e98b8a80130024017ca770057000463f40098316013c0968e7d1712039c0778b8b001210cc697811f1efe13940598b0d19923f341a58b83170a0db423983bd170d0026027818b025a2e2473e80e704ee34ba000c0a5005600240178abf019e026c0178abf019e29dc0698b7900022e2c0048b2100a62e1c03f809f16ee012c1138a85204e0a5a04fc04900de0282025c02b014e012a04dc277027100be000802e80af3284040404b83720842004c00900022e2c015813f161a05bc14280a5014e02a46a38abf00d6035c53b802901ba2de40298b8700022e2c1dc807f150a2d347ed8a6d0436175c11e82370bc22e3c5bb90750a3e2e12004c001005615c40298b8708de00240258b0d090e127c02b8abf02922c8406b80dd16f2026c0218045150a2d341198b8304360e5c423409b805611bc004804b0002391c0a3856f0ad6310202bc001005615c4237804b091a028c01e838b1ea1012e0158009028e1cd2004c04b157e000402b809b0011015e05c8053170e01fc0008b8b0772012c55f809f164203440718b83005612c4211805715d203c473040d18d2a19cc1ee409f80962afc0298b8700022e2c1dc802b00fe02e4052818b02d203445c0809f15d2038c5c1805709621a6430c81931cfa04a40b2405780022e2c054805681c70e5c06ccca119d103460008b8b02d2014c5c3818b005602e405280d1032606541728b7901b229dc73e8faf01e2047c2198b8881a300045c58053170e01fc04ed0250c31012e0298b8700022e2c1dc802b0172029406780d301a229dc5bc8b21009205a404e809f17020b9411d81950c221a3c37284b100962c3204fc0f11b4102760688b21019e02e45748e7d1b1a18546488136807704d40728ae88003133c0158053170e108c0008b830076027453b8fa10baa176c2ef85f50cba185c33a842d087a2e24574811702d62e04586817101ea027c590813f08de120c1be8b84813f336414181471cc62e1204ec03b00022e0c211802b0172029406780d7157e2c8421e8ae9013a178c2f285f70c2e05ac6c68b0d028e34e204ec053170e33a40a381491c8a2c3201dc03b01ae2c84216843d171204a4574403b94ee10b421e8a9e8003108c0298b870002027c04e83b7170a396421e8b8915d200ec151814114ee2a7c0714141970201fc1b5896a81c700ac2b5857100fe02a405280a7014629dc0718b211a8e365c55f8b791c3a00a47e28213042e36945bb40e394ee04dc2ea85db0bea185c35b816b19b2038c8398b0c826f) (q (ReplayFast.packedGroup 6 0x253408682d115da060c5cb40099e9a37d2003c65913d602c4808400393b212d2000c00900560d3c0018007170600a40008147001e0e3c1d18abf006201547ea80bb1a19003e001802900222afc0008007170600ac0078009005e2c840ab815d006e304436c8b8919fe2c341a7800914ee38747ea8c0d16b217542118d7d087a17d4025403799fe09446808e1d006d00be0018029002200040038b830056062c0a3836d06de30345c48a7709422d4c5c58df302c100460018029000e2e0c0158ce31ae2084c2de8cff171a15145bc8b8f047a031402a40018052000c000801107460242008c00100ea2afc008802f005600240038b830006003c1f38d01006f1b243ab402f81d22c34015834f00123f542ea85f501ce2ba40b58423009e000c0148e1d14d215242d38fcc8023013c00780111f9629a2008cb8d157e00ac1a780091faa175c30d80bb000e2e0c018800f020a010c5a6874109b607140e1807d0022384a014c02900762e22014c0071706000463f8a77005a00ac1a78037157e00a4815802f02b62c82014c037157e00040148c7f14ee001c5c18b8505e217542ed865d0c2e011c0c2817702fa2e2c5908b0d1f5e2c5c0a3838f0121011e01b8abf001e00a40238001000600a463f8007078a00dc55f8a771706051c0ad8b2116a640c45c54047807a068a01bcb8d0002003c0148c7f000e00ac53b8b83170a0bc41a780091a1e02ec1ca81471c26136c5e08b4c80532e140038b8300560d3c5c6803b171200a401e803700862afc53b8b4d14d2136c189403b80060db4015402995d2000c015800f0052108c2128b8b078e0dbc01d84431f260e7c60a834c807729dc2218b85000e2e0c001800f0012051c6878abf19c605641cf8c1d1dc216b2014c00300560dbc5748b85000e2e0c015834f001e002453b802d005200bc2ea85f502d6204c586402f94ee002402c8fd51c3a29a46438abe8053001c5c1802d00560d3c00481471a1e2afc0ad815916422c3445f902a800f000c1b3802a800700ec5c5802f17062e1c0048001000600a4574800707760edc5c78b850a7a10a2014c0e712663e8c378859904ee345c21b87e4800f00ec5c58003000e108c3124007800600ec5c5817b005e2e0c5c3802b001200041b583cf171a29dc38180c7016e08d431e8d351619000e0178b8300560dac5c38b21005e2e0c0228049171200ac1a78a770006001c0238abe800f032c0008091071e0e9c5c283b707ae19c43378c910cce40ac003837e800729dc5c38b2100762e2c0178b8300560d3c004814700522afc0ac8b0d02c6079400183cd15d100a6065800900523f542eb85db0bc2185c0408d8f1a0a0e3c1324003828e29dc01d8b8b00922e245c3802b069e00240ac8b0d02c6079430a8613192218148158003026a11bc25b403b80922e245c3802b000200ec0a38c7f14ee014c02b8b2080a7000402985ef15d1015e1a7809d1f5d014e01d8147170e0ee40248b8900560d3c0048173084a015c53b80530bea016c08a8b2100062c7a02bc02f00ad00ee5c383b900922e240178b83008a00ac007803b1642068c574805b00a60dac53b4053869e014a02dc42502e600242fa868f139612c4586846f027d014e06383b91965011e00780091026011c3a5403b970e00ac1a7800118fe29dc35d816901960024338867300ba324430b8fd500b62a240cb8abf04be2d346438b78805f01245c48b87001200040178b8b077200ec5908c7f14ee3e845a985df028e19d405c86c080770004029802f171601245c48b8700762ba4212830500560d3c0078009139617ec34384590f4a2e3419f8d01111900ee000817718fe00ea017c02f16423044000802f164205ec5c3803b94ee00ec0cd402f805e3494574402f805e2e1c065802b069e00247d085db0bbe185c33a8d8d028e02e41ef4049970e0004024807500d22e0c59080cb00560d3c0048fa10bbe19d404d80b9014219fc5c540b980020e3c1cb8091157d02860048b831f42177c33a80cb00560d3c00080a101722afc048838f07bd02e62168149161a0f3c0c084bc814300243a5409b801201a45c18fa10bb6185c59080cb028e344455f8159161a058c0c9406986d200aa024cb87005601241b48b82809301246088a76809300240008049018e3e842ea85f50076302c0cd8b8b02ee05d40bc83b915d22c345c081130dca0b5c3c0403b8012051c0ad803a80a72c340ab82468057003c15b802a8077344455f402b8056003c236402b9712003c5fc832d17121114007c009001e2e1c0158b8900761e3c000835106be2e0c0348a76809705ac574403b971a00ac00780090076014c193809b06d6012c3d787b3000a027e080819080973054025825b0e25026e015832d001e00ec0298327171a002419f87af0f62141c3d94053970e00245c18d75181a2e141c88794807700ac67b8d77009500ae0078b87081a000420e84171706014c22d802b071e00ec03acc7f14ed00ee01d8009018e00b47d085d70bbe197c33a8311062a0bbc1788b85171a01e47e686e109b62e3c5a68d2d09fa3122029c00f170e10745c1803b00121e3a01dc00106aa2d9453b402b805610745c1800f170e0024000845b0f260e5c55f8101012100ae0078b87084600ac230834f083a2e0c20b840d001200041b88a77171a031c0168fa10e06) (ReplayFast.packedGroup 6 0x3b743e7413f855e330209ec4c10a1604f209cc1b31ca208b2096ca51025a2b7209bc66b0abe032a095c333008208ca094c10100c504865218754822f1174230829e822b0af48254037806e2b4a089cb3f14ba04ac56d41078ece3ea4473401397be004a07dc577136103d6161852d0c6633e47cf40f18056300458940ef98ba00e2076cd5f05b600fa072c52b092e137a043c50b04c2070404340e3838e08ca06cc2bd1e61000e1c480031ab9035e2368be681a7114c00740d188a23a3a067c2af047d03366ed836904d9032e24b8412818f12447bb40c3857a4242060c1d115cd02ee1688e6e81730d3c3b140a1800a1baa04fc25d0a9d027612b8000812b3c1c015403b807602460928107040d02161fe8ddd19ea05647e4405994764074119402b805625d202ac2c700a900ae048809d132200ac4ca80590072264a02cc86d00b226040428ef9131213bc260850b012a003c35284490f0100ae04e8991012221b42ce808f011200ac4c089931d120c34080800e813b024443680b9013a2654015831c813b359446c809d10da09841a0809f0122248c05080848173359404f8091124621b404288d90682098404e8e4b132a02863d6800f0af23aca04fc08500c6040480482dd08ed02464368c5d132a001437586c50d9e18cc32d80911322393c6b281bf11b20d041308ca9013a392c1108063029e027a04ec0850a5e1cdc4c0409190da31744ca80050dd61b1433c869f0afa02e40df809d02020244050800f00c606dc6ef409d98ba2654002809d0f02091480b40b99a2e02764368c5d132a001437586cf0cb61b342ff86c50cf202143c080b9037e070446c809d0ffa052c122900f03f204bc0db8cf7179102763c080850202003c03181b71b96027420a40b998ba265400286eb0d8a19e438e8287017203fc080800f00c606dc07c8db10822335c121898881731e040ce82451639028604284e31c7202761828ea51301024646c85571ca6264a042cac312fa264443685170f020144042809d12460244007830b08a6171c02c89810a563a9c313866306ca00e41ea899303b2019475682028123024404a408592fa21b43c0805112ea264428b899508ae169436286cd010a17fc0808245025d027e08087fc810b1e0422b86791322003c031830b1dfa2b5481984951302262404288d8813b25d4436897d055e02740808781033a09140288de314b10276157897d10da264428b800f06162f142c9827716ad02563c089230b8e264c04f89911fce2624086886d0a1602744c48923012a25f204fc5c70f5a3f9c3864059924602244ca85c700b225f44ba8c39131a3be44c48de1001e0fcc3c0844909563c3202cc86d0a2e0162048cef303750166491809f011e265401c89930b16076426080590d5613da02cc923013e023c4ca80391326162c3fe84d701223a6405f853104ba25d45708058813f3bdc04489948073171c29c90131e8e153a015c975124626542c18ae105b6133404f89911aca393c46c8b05039600ac81e85310cae3eb43638c011b223e142d080a703ee00e4191803e813f26542668ae112ea248c2c1871d0a2a02240c885a119961b3c298865b1ede236429182fb08d102763d6899108c221b44918cdb1a96264c0ec850b15c20b6c5cb8fcf15f9026e22e8e9c812b04342314091932225f44c9869f15e6260404489950d3e2bcc4c086790b8e30e4484800f06161254229878080d3118403487b281030e3c04a406980ea1ebc034800500fb022404f40698886116c3d28e2b00d233541c487a70f121b0c5fa8d830f0101a622180750f5e1e5429587891b9a01a203ac3271a0101a6080874a80cb13d434e8e2280bb063c300405b9ef213a202cc2c51c15015e2c28e0a80ab126c29786be80a7237416688ec80770c14680400f80a6003a018cf33000100be6ed8aa71c49003e01885c7129a26bc00786550dce39ec298854f04ba329c4c2400f929a26bc00782d10c92261415e827120a60ad2007ca1500aa284c01d8903001e00ba02ac03b1206073c01885c7129a38947ba8ff3006200ec48185c71ada13b44d788a10e7e1e746318827033a063c53a8b2680a73174018400f935e253445081ab1eea285401d8903039e0734509850b00a600c477c800e80a7228450a8a130a161e744e7806500a229fa018c8a100a6284c50b8049011227b4295894d135e018c28a80311e35014e01d8d651205012e16686fc8093285c023c9af0076240c0248005130a00c482d80631c9600ec481852b13da173c023882680933594509403b935e00ec4a689850596018c0258a130aee01243b788a080973bec01d894d130a0b2c161858904a9012601d894d0586084c296852f142627b40258a171c9e171c6808f67074216242aa825d0091012e2968a130076253416185831df601264a6898505962d7c17382050ca63eb45fa8531197100ee62e803b0a5a284c263852f156227b2023c18f0f3900ee50b80050586018c725402f805e228201bcb2514a900be4d7850b09de16140178a1720ba1b3c32d879d130a018c15e905b194e32640c7825d0a56209c119808d13d900c615e8984805f39dc2e38a15135e25342bb8063005e3a1c4c2402f929a26bc29585bd13da127c2538a0f104e223c4c2402b85860984014c2d11c15004669b8fd11ba6121a007c79d1416))) (q (ReplayFast.packedGroup 6 0x3fe40f084fb0a063d146f28405086a03fc0c440618132346c67382af05be0a6414d8061049a1524666801513d23caa030c09900a6028c16f8d1b00c20a1c7a9827d04a6132c2538eea80c30264143809905be346c673827700c21c14052406180a60b7c04c80a3046632ec14d82991a36018467382af04ee1c14618812103e60b24617807b014e001442940a783e601ec05c87b710a6181c42240a5855e11b2051c2df1a36339c13b80a3014a00f458040a59e2e346a051cce507563882029cd1b19ce09dc02980a30232315c7fc40a38146346c6738277014a009c575843918ae04ea052c099050e037c05280a70146346c6738099055e09dc07f87051bb614340aa846d028a2fe44f98b3e80a7038406a80a5014e028c0308d1b19ce02641578e4d04ee078427d8503053210148068de5086210d414380ff088208cc7cc80db15762f1c029800501e1036e3b480b88133036c0718e4d1a36339c04c82df027e09dc0f084fb004e403407f8d1281c7393468d8ce701320b7c09f82771d3e10e4624828881b73934547806701520d1c1a28c57013309dc6b18099054903460d58138818b1e9c0c789b68177071c0f0820d1c01026621c8502812f158c341406f946a22d40ec896080db15e4678406b858604f2005c06b018a1b14050802b0e2a01b4037871f00d615f471680c50d8a19040058099012e3e9c5af80bb0dd503160158649018a1c7a038c5771eb901ae38f802b00da01bc6b3864d0c1e0af439d807100da01ac2e386f90b7a123c0a940c580da01bc6b3407180e21cea05dccef09e207d40ee40719f82171c693806d00e201bc38f872f0056003c23c8d66810b317451c8101033a001418d8b388103023c080807d0112018c040800f1e0603444a38725138e3a6c2898451018a1b1436186cf0b6a1a7c33c863f0cb6103c2af8563010a02ec8338e7f1e02138c61584ef0782188a068c089001e01f4781806309ae14ac08480c58a260342040c07d0b3a3cfc0318089134a427c0078fe5133501f603e8081018a022406d89a4810302044d980c5811e04040408089018a14540718229112638ac362867901121454031857501ea0af435984d91c22224207ac0890a2a21a2071c5150a0e038c06dc0db001d038e44e852b00c615d4186886b057a16e42ad864f16ea2fb48298a2481b7160478a84471aad0316040857d0b42018c03c807309d6022447d808f005608a4367865b123a40e46538ccb09520974298906900861af40424081867e01f406d80c500c614ac784808081b7023c080800f018a14ac1868ac7067e26fa062c089018a2692021c4b3008602ba062c08900e623ec02f8063067e0216044894705a201cc39187250b3a280c2838e8b1c52332c36783c10a6a196c04285b505ce415406481690c6e07641588030810b141c040ce4b00f30af4015407380e6040403c4073811e0284362869f0a5a15f400282130a7e326403c807309ae010404287bd100a401c0408dd4810b01cc3e3808f01421b3c32d86c50d3e001403c8c451baa402423b8081860a021203cc079057e00aa03cc59d0426020404780790a722fec2ab81b31c823c8a040c00500c614b4725407980f215f4031852d09ae1a2203cc52d058626fc7ee8c9480e7051c04780730382051c00282c714c621ec82d802a80e7051c10984d700e6023c00282c70a5a1dec03181550dd61b14367869f0cb6138425f807901020a4c803407980c6001414990a280e70b1c296808f000a1dec64a81d30dd6018c29686c50d9e1a7c32d84e1097e01e4040900700e626fa040c0f5195101e603190a3116e01ce021872c808302040df8041011e14ac002807300f20b1c13c407980e602040df8041011e00143e3880b05860984050839d0d8901ce02087db011e14ac04081bf093614fc3a94041922214bc1c78eb50fba02040df85750b721acc32d86c5008220343e4903d01421fba020c5750c6a26f413088b4806b00d4080819c806b005415880350202005408e4035806a040402f8015147a01cc03c89dd16320104047852b103501e602f8ebf00f203141e183ef01b6050407182fb168d01ce01a8ab70202017c00a8b3100e62ccc1c98041018b2ccc1988b2f06a62ce2039c03500be00541098ce501c20b8c06d8b2904662cb452c823b008631dc59780c5167101064ee808f139900d600a82b10202017c00a8035033a010408e869316c60354672404180e60ddc66f8041205d052e158819d167204760a2808f1b71017e0a68329064e116c00a83fb0202052c0e38319029e006c05180ab00be04740ab80a30156066400d811d0562087c37a808f0de5055e2c88cc6829b05345a5814f82960a1414383391dc505360a5845b1aea088c6388cf7029a0f942a49050829b116c1bc414b829616446a5414b802a37f415881031eb20a220a4c71b18c905065b1872710c903a629290590a5100561fd8f6309a6135413b8a41020603f45a38c21014602ac0568dfd05be37ac1438ee91ac5001e00a81190b32101c19f827f000e0a1c7514007802a04642cc81410036008419e8407067e20a4074827f00462d1c72783351f92001a0a2cecf0f6505061b480158046005407e8c92825b22f43a7812c827f101c13f85030d01005600a8407023209fc0118599027e31cc3408ebd036904fe203827f027e) (q (ReplayFast.packedGroup 6 0x20dc4dd82a913f901562a0857501521bac72586cf0d8e240432d8f3501662d0c05b80550fb214bc40e4055921615d402a903d134502de3f588c9024a2512059c82d120e04944fa40a98af625cc16088088083010460c40a5800a1dc47b98f3d15be181c4d2405b93f629cc29688f8809b0a2c047804d12ee0a2c43e8fe913861334052805b136902966b0878a80b70cfc2a1404d8516023c054804d00b60974168859d016615447898a35116a13345fd8aa503ea06cc19f87a306da0b6c0528b9481670a2c04780a90a7228d202dc28b00b60b14780828b011e28d41458aa50cae1b1c5f7833f0516023c78c405b811e20ea026c0a905a20a2c04785830b42332c71486c50d861b3c31f865b01661924026884117f608145f687fe809b08f41e082d11d2a05a40648537008b194434b804500b6013414740a9851602a2059c60b05cd02a604780a9011e160c2d086c30c7e1b2c35788b503b23cbc2b084f68153143c45a40a780ea004a052c79f146d028e15e8ba2813b1ecc01180131bc6014449482db151901ae0c78dc51bde3a52011c02301de0272011c02313bd019e2bb852d0edd00c629586e2804722242778013014a2774285824f05b6008c01881d9127d00c600981ab172d008e009809d00d60b6c2e385bd049e222428584ef1bfa008c0ec806700620a7c2c880a31e8e2e5a051c233045a00f4671820d162a14742a9402380260b6c444850b013a008c5b6406b813a00bc3c7888901462774053806b002623140ec85850aee02a447780d911a102a604e85c7002623141688c050faa200c0c78c3f04e22342053c0a513ba237c051888913ca04f2052c02f0139028e2478d730139027e2d485af0b220a7a04ecac300261a4a04cc38d0b3500be62e8d01005e359463482e11c9e3d9c2e3803f074a16f2017c5c7005e35b414385ae81270b6c01f8f66805f171c2de85c70aaa024c22f845d0b223b9404c802f0752376a04ccced01320ea4614832f0502393a04cc4e7099237ea012c0251485024e2e3855501260dcc27684e70ace0a1c2d5409398ba2eb40668cda810f0f64546407b813e3aca004ce4f00260a1c004407181760b52033c1d909de15ac2b88fb30a1625ac5cb4023838206fc27784d70aee23144958067004615c4137856f1f66380c48d82bd1ae6123c03d8205056a193c32486ed0b7201c432a8d9909ba24f465385310946076c12e81ed02562e4203dc585045a097481f8e0a804724ac0e088c5037e13bc701891b057a171c6b98139038223146f18a7b091e1e3c0df84d712561c442bb8c090a56137449e81bd180a008c0ce871b1675019e2b58591053e0a22030c4ef05a2076404e8bba8017002c2e4405b801617c2022c00b0be5008600585ea802f002c0ef4009802e13142cb85051e2e078c19d84c50a0a39e46768d5f00b600246c38c0c802f13147278597067614047ad8ced180d004e0108013002e011400b8c5d13c10116002828700cd00961438e1c80433174561801300c21f4c15d8101002601843e980050e0618ec5fc859704ee0a5414382150125004e00b8889002639dc6f18021008a0404561846d17f21f4c53880251b5a2fa411685470461011600980211bc639dc00b888900f6092c0e48c310fa6011203dc78f033a0522010c0131bfa005c76c89dd04ee378c73b8d170f1e222403d819d0e363194169829d03c22d1c649846d17f2008203dce77002e2224080846d17f201ec0f08a71000a278203dc0131bfa0c047a940138576004a010ca1d0259004e73b80171112004c0ea8e4f1112277403d899f11ee021c51c40138026378c5218c691936319401081011eaa11b45fc87d314e101ee03988f280cf1e3c0ce871b1671018631d806102022fe2030c2871795009613b82891cee0094022c0170f1e09dc73b828911120054080846b089a0674538829d0259009600b878f111211b45fc8aa914e224e414e8299176604b44e480dd034205ec2df80d68043393c010402398f62d1c5ab4021828a006608380731b71005e010801700320bcc011802505be0114013402580320bcc13b8e4d002e00840308025068e008c15682a709f64034033828119da0a52033c2f3068e0114240406180460bcc7268277008a2a42011c2f31c9a09dc0118cb71e4e17e415684fb01d5008e1798e4d04ee008c012c0b50bf20d0c808402385e63d141a384c501fa1d82010c01905e6393413b802101e6009421c8f628043006401080e70049008600c8017023200841798347098a09dc2b685031f06393464984c50ada00547858b4717be2752010c2f3008a308200bc01905e6393413b8017003a008401184d11aa20d2419b83471a3633cc66f8101015200542518918804b32dc059811e8047007400b82f304ee00941a383451482008a029ca4b14ad009600e80a901660f2472d40238b2a0cca00cc053004a008c13b801f05fa006457582ff084e0d2c0548067175a347c2c9846b06ad014e030807b0bf20d1421583470132014c15782771a561544126801508d901ee726827700f638f40fe807b01320abc235407b9c9a09dc030843308560ab403d8347016a06d2030c0531bc60d5a029c27719ce346c030805303c63fe421c84cd1ec501ee13b8433086213ec7fc40539a36014c1e2807b0c5202da03dcce71a36018413b80ab0236) (ReplayFast.packedGroup 6 0x2241f38003067e30b4006803301421b1433c801b003b389c007401b807a0f9c019808901421b3c32d86cb0d5e0014261909d0afa13040db84f3194e14c412e8940800700f400c808904ee000c19f8007003a006c05580ad05be37f40f382870dad001e18b83250066001c253808d0b7a010654e82871ea63abc8344007800e0412001c03d062e0c9400c803301123b9c047849f071201046db85c507c2000a047c089060a02843628679001a38d42ce803d00660122039c2ed20e1000e24f90a11b0e3f246ae8559000634ec61e8567016a06d41564041841a29ba00cc01900820204047810100e600142ce8098808301cc04080a10d9e196c3618bf5000a023c33c81470082167404980330056239c385804920b6012c6538c4d0a62032411e84a902d20f0400589e708aa389c006409380260202047c6c50142020200cc08f000a010426b807311ce00ac00c905a8083024c05086c5000a00f402085b70b6a1df42be80e511c202a422a8d69060a0f9c2d180b3985a0032054c02b0eba1d7a04cc04901ca23ea049c093206d010626b803d0066040402040958a561d32049c28b010101f60498e4e80cf02544de4061860e008a01ec013005100460158011006600f4254839f00fa019c030407d8f6640e43c4406780fa02a2030c4d7011e3f44030403d8022019c25a4011805600f4008803301321ecc054c049107e289c18189c0813300f40088033000a02641cf8789059a40e407b8f3c8133004401e803300fb0284367865b0d8a0e7c0318049187620bc78889b2807b004426b8eff019d004626b808f007a003424f801100c2019e24f8d7280c30b6c3d982b108fe2f746088016807b00cc01e82db00ce003c0ce802b15c22ef43c2874b202a1dd201ec46f02863f1c16d819d00562b8401e40339bc200ca01ec00d1e7a3dcc115813303f62c2a019c7370066018403e81010079018608082dd006633dc25a8ec500c1019e16d82b108fe2ef2030c2b1028a067459b403d809a2582019c3e70642128c1d683871d1a0ecc0308c51007a00ca030c3211d1a323420b837880674064030402d805a00cc52940618642128c67b836d1d05016e2b68248808b127c00640299586020402d859d043200a402687ef008a063c3bb4029820200a202dc029126e04040264045809a15f43f78937058a3ef46a640298052011403c878a808b00a42ce80231ffa0ac403382bd0562008c6f1805b00a221ba014c0231ffa16746a986cf0cb61b0c31f8bf5056200a43bb8fef0f16310c5d48e6905ce1d5410c83c1047a3b4c064804508da018429b402992c2008c7fe8d530d9e196c014809905a2426445a409980463ff42ce82b100cf21f46f1805100b711b454940298046167415880291f7a378c43e82db1fbd00a602680231ffa354c367865b0d862fd43628f011cf6397c12e8531095241a4021800d209a003a00bc1fb165900364db8017145600bc0064017801a317400b402182c239c4117401792b222bc00b828b004213bc068850b03b20b4416d8b96804300340778a2c802f005c0948028802f0b444858067115d00365178029001a005c010821300aa256c4c7805b14623fa4458405b945e005c0068021042600a402a895b131e09c44dc82d107d22fec29c8d3f099a081460082b5016e3e2a010c021002e35945154021802e00a402a890c802f28bc040800d945e0284367865b0d862fd436586af0d8a1924002828b0afa00a40a3809900b6239438488d7057a416c653804b189a05a411e80c90782005c010862b0c0a00340d481351f21016e51780a1013200a402a80730d9e196c02d4099805626dc0098a2f01421b3c32d86c317ea1b2c35786c50c920014145857d0052051c15e905b194e012c62685cf019205a412e8531047a0f042a883e5002e08148284017859a0af45f582b90ac209d413981350c1231e434b801709ee14da048c01302bd0156263809880770c2c0114029812203bc4db80b300aa024401d80a9017e3a6412e853100523b244ae40298b0a02cc0548e0b005232d2059cc5d0121015602a8a2b012231742a08577136e20cc4fc8959018a0276295906c807700ec00980b311660ac404e40b38166004c0118055018202e441a895b13721ea4508818f00a2114c09785fd1d2902e605c80b301821e6c3c380130ee60b4403387650e9203bc16d80d10f56067406281d9164502e605980c10046014405c8809100e003c1858453018a180205cc02301660304028801301721fac3c8894b031e0c2c2298600817302e40c78832817302cc01180d3004602cc060805101520b4405c40c18026008c02a87c5116221e444f849910ba1d540c7830b08a63bbc74a40b99ad60ba2059c5c7013e106c2de4091807628ba02ac03b005e28ba01dc03b00aa004c39b809080b722c44c7890d188a26e202ac08f00aa01344ad405599da0154561403b8a82016c0aa81bf016615d405483f91c96023c35e80b911621f144268895098e00ea05cc703011e143c28c8a3100aa008a02dc0b300b62b0c059805b0e52015205bc2d904e2192c32786c70c861bb46a9810f067e287a059cd65012302440478a2a812326dc05086cf0cb620cc0628f690055015672781bf098e35942ba84e7018201d419183050a761af410280550f8a2134048889480ab15d402a850f121e)))) (q (q (ReplayFast.packedGroup 6 0x323402c808b04d2327c02d81b506f231942218009003200747cd8054804f1cdc00989e3154a02ac06a8071008600f413080b90055003609880c5001a030c013403f833a02b459a4015807e026c023800301ba026c02380150202052a02fcc671489011e561803f80ea0cfc04d805f0202024c04d8003007e026c02f80490382010a01fc09b0202020400180ab098200cc02f808f01b62df200ac0a70b3200541fd81030192000c00a810107f6166408180c9012604041fd80150b32040c064808101fa09dc7b18a4119ae02ac023813d007d032666e8e76814b01e425284a7091e01c4033802b001e0b342bc80c900921dbc021873f014a000a064c52b0a5e000c39f804280f301e403840a581820fd4052867b01950136055804d01920122026c0e10099038e0568f6881c303840158071059a02b40a840e1814202ec007804500ce02ac06d81b08193142c24784a7094a00ac054c0670a5601c405482bd1499031606280c90019025e04b8c3281bf000c06ec0d10091036e2858048813b15dc501883d1d8e0c6c04e40d9821a0a2c4de806f05a20a3c2e886ed1cbe2ff405d85bc81af216c285895481ab00bc0244077869e01da011c35500450146028802281a7144401140d18a2e008a067c45300450036245800c819b0e2400640c987160032062c4090019030e205800c8183128400640bb893a003205cc2bd1a0502962bb8f9c810b0f1468c40818102018c0198085014a004c038803d015a030a05bc1e9004501962858064816b09c42c482cd057a1acc36a8c891fe204543208c8b095e12b40648291034e2fb2001c003146d02be00187b2815b000c0a240ab800628e2054c0031c85029600189948143000c82b409980062f6a04ac0030b3d024e00187e0811f000c47f4089800624a2042c0031d8502060018eba80fb000c37d407780061162039c003144d01c600189c080d3000c4d540678006281202ac0030f990136001883e8097000c49d4049800622e2023c0030e0d010e0018914807f000c387403d8006259201ac0031021007600188728033000c440400b80061fc2004c003114d00162848022800700746b28035000626f400281010d9e196c3618bf5003a00140a380090032000c51a87330056003c2bf82cd189a3da465389610dfa12a41e08169047a098c298800b01fe41a40578d7f001900d600480190006417451a401d807e007401e80190006010c49280350d9e196c6228936808700740048003146a011c00c403f803a00f40048019000609ec48b401d803a00f6002803d19da131c274805515660e342948525007e12845558186807b00ac00180a10d9e196c00c8911188a26f201ac0090032000c82e8966800b00140248d65000636e401a80151e32019a01ac0030095001601e8049000a00d43a88042806b00f40aa804901421b0c5fa81cb0afa00d201ec03d00920284367865b0032000c0268737122236e465489bc809b000c01e80331aca012e7a18db900cd012601e80190afa01247278d65009a41743618bf50396012a026c0491c9e072c6b280090afa00f439b80750986354c5fb803480971cdc01a40498012000c5cd40479fd200aa004c5390012011c024804b02160132025c00312c1012626680470a4a06cc282404784ee011a021c0030fba010a023c2bb009213342cb857307e20284004806900e2018c02584cd0b2e15cc20586290176011c4eb404b8d862fd4362868b0006012a038c629099a165c038857280d301240048629099a165c2b983f101421b0c5fa86c50d16000c01e80bb00e201cc031804b801a267423a837b1c3e34fa024c33f0079011e07f81cd02a9002629c803d1cf2002407640439d6a392a01acf67007e0b2461781110b8500a671d800c803b131c014832300f9006601e800310f622d46b2884f0586000c45a84c700ea0c8c03188970a5e371c03a86a080070064001801d006a15b41ff83fd008e05540e3804301d1011e080801c806b020401a852b003a000c00280a10d8a1a7c13b810102aa06fc27086a9097e011c6c28084808f00740808003050e0552021c07705a900d600189a5008e000c00e84d70b3a006401a86eb0d861b3c5fa865b00560b34665853120d20204021803d00d20122021cca704ba31342548f11103e27dc0218d830019012601e810106320292023c0050101007604080470006007400280a10d8a1a7c0df8049012a269400280a10d8a1a7c0df80950006207c00280a10d8a1a7c0df809501421b3c32d800300563c443ca4049803a06fc00c81cd038e003c2be800501421b1434f80950d862fd400189a50f2a01242d1800c809302bc323802a803b006400181551bfa051c05086c50cf2192400280ff01f2018c00e846f001e0394398820b082210541f8856307ee2c240158a03213e40e47c8804b0a661a4200ec003000a028436286790d3e1674006801d026e012200ec0a10d8a19e4105801c8037325c64682328023119c00840038036000c01e80330032167423383e71c2e004200dc03d07ce000c8548c2d001a006470b803301120284367865b0d8a19e419f801b07060164047800f213a389a02cc033186216641f3827700b20734532851b0aa1016602c822d0a4203aa047c59904ee0974134826b0236023c164884b0559023e17382eb057a09143a1401b807a) (q (ReplayFast.packedGroup 6 0xc003800b00761ef443f805b1f8616140108676800f002c6f18011124e2154004876b000e01445508331005e0152018c003002200c401b8927001600bc3d8803b10c621c43e580150b12418201dc00b007a378c028803b033a03446dc8a5a806f00cc008803710aa16140108e3f005e1bb44ff865b14c60ba201dc03d1bc600fa01bc0d3001600f46f18011008200dc7de803f0eed00de008803b006e1dac02880cf00be017401787e2806f130406980410042161400885c3005e1b9c37487d70d3e1ab402b8e7309c500b6010802c806300cc0188de30022002c198803710aa00243b5800700a22a8201bc00b066200f401b80d3008600ec5e7404381a60104198803d1bc600443bb894900a2018454b403780160cc401e8011009a00845e88259179e2e44002806e8063004449380370086218c438889b001615e400a8589057a125c01888ba806f0044493803d1bc600dc025800b00a201241988059152d00de0088927007a378c2bc800b066200dc54b80510f6a1de43cb80150b1214ac24b802b057a1b8a01bc06100a5001e0038036806b001c01a400d800e0032031c00701f5017e003806280b7001c37b4059800e0c2202ac0072155014e0038266809b001c441401980323fca025c0070f4101260038a18808f001c4a74043800e2292020c02103b20b4473d89310dd215846e7400f800e003c22489b28067001c007402d8a16130435840158a6200840208033146a00ac4df8015000f006400385bc802b0af42bb801900c601ec00787b1003214ac5018013005a301402280150636183441e4041804200cc4b1403f80a22a6a010c53100321534277803f06da0f1401082ff05f6148a01fc3c5066e0d1c17f8522807b004416d401b8036003a01cc0c1002500de3f4803b1f7900d6007803b00c2269a001c0ef000500ce01c8002805f3bdc001402d9d32000a014c0bf0005009e66d80028047312c00140219836000a00fc45f000500762c980028037118400140198b8e000a000c2870001005e77c8002802b033c00740078006000408b8006802735cc001401198ba000a000c00318ba0b6c009801b03d600040088019003622dc00884ef003a378c16d8a8d002a3c9c5d680171769005600e8003002a0ada00ec0031df2000c36c801309de07ac00882db000213bc00c8fcd06d202141b88bb7176a021c5dc4019977e07540f881f520f62d9c6388baa802f008c5dc40138032005c009801d0002006c799401d83b21ec400dcd81000500660098754802f1dd4009cd2901620b6c008801700bd00460018c5d15c10036224800e800f000c2dd809f0b76001c2aa847d184e0032003c003000e00bc2dd85a90ace16bc05d84a3002a321404883e507da1dfc70c8c1b003e074c0088c691cb5004600185bb0b52164c00a8fc70b1e3fcc01784a5033a290c3aa8a63025a014c0898ad1006e08e426d802d034a03644554007800616ec2d48569083e001a006c0030b7616a42c780150a9a0f447b040099f7a142c42a4007884219146ff80070012000c56580bb002a02441438d4b0466159c2a4877f0a45002e0178002800f10840038009800616ec2d74007850e000c21085bb002a16a42c7800700360de2003cde3016d000e0018009000e01d40538015056211340054003801a000c01380030aee01c40048081008e00aa006c00d000e00cc06f400d800e00cc00a801301120b6c0488bbe8017001c00a846b007d002608080078056001c00e8d650b0e0024031800d001601cc03882bd13dd00360318009014601c2005c01d1aca161c005825d00f2018c00486b30caa329c038400b801a00746b2800b0156062c0318009014a161c00180790daa322c03882cd00420124046850b0151002e005833f0025003600e8d650b0e002404080a10d66195400680e30069003600e8d650b0e001c00580a1001202040078a9502661b7433e860f00263594001821307ea2b5c06380cb02a6355405e830f0106178c342809900ed002e00e8d65000e003405085870012084c04086b30caa0044025802900150046040906f006a01f405a400d803a001c6b28587000601c40318009014a022415e8c09194a1b5436e825d0316322c33e8021011a003c1fa80cb00cd001e00e8d650006003c00c8579003a018c0048007011201e436a8c8b00e2302412e8b4b00ce011401e80cd1d0e3d940e381cd0019001e00c801d0026010405082bd008602945ad8069000e0042020c0190af2018c00486db0d46004c03383e7019a02cc4bc8305008202aa023c0ad0145010e05082bd1d4a01a200cc01d0032125c2bc8009061a01c415e86d100da1b74351864f0cfa01040558bfb040a010c5f6803c808713340098277067e165c2b9839f1c6d0106595804880533c44057401d803a15e4007401d812a018c01580090d6619540218049188a01c2004c01d001214bc02140098012019a013c52b00cd007600480670a5600666b280028013009c004801904320b6c04482b1177d0066009800980320024013800300230f9c00884a7180a02345ad844b008100260048089067e02ac2c2802b0156009c00184c1009200f413885b10b6a07645aa831f0c8212a423880288013002400cc027000614b40214009804e000c19f83e70b3201342de8759000e385c05983ad076a02bc0ce8c31015a) (ReplayFast.packedGroup 4 0xcc03189b307e626f4009c4c10025007e0ec80211cf60b4402086e90dda07fc321865b051e049c175401d800a005c43d8009801e002200cc0110031001e0028017000d006e3d880310f11001e003800f8886009c019800f003611243aa80310f61006e005800f0022110c0138a23115228940178952801f003c3c440078016001c0088015137a24d401a8003137d004e570802b04e215942c64007800a001c00d80050016001c00f801314460044002800b0026001c00f801512a600d40018a248027002c00e800707e600dc0088015007200ec3f68f0d1cf612ac3738679002640d4022881e8077002c003801d006e017c0088015007206741f982c5031e017427f84d914c100e601c85c1209a1b9a01bc005003e00b600583f3002225840358f0d10762ff401c401d805a007201ac01d09de142c0ec8aaf04b229fa016c789005a00c600580110f5e1dd4017c50b008100b600187b08047004400a401d800e001443d801f001300443aa803310be22a43ad82d100d6025c3e384ab0071001e0038023003a009c16d89271531001e0058023003a2aa400380091531001e011801d05b5001601880110016000c00380050eaa1e2c3c6802b005a1db2002c03d1bc6000c003800b006e00bc1988035152e014443e887f000a2f3a01bc033019e))) (q (ReplayFast.packedGroup 3 0x1400b80088037002c0088a3512c6006c00e809c80370014019800f002e006c01c8a24801f001400b800e803b00040028c970051006600b80048007013c000c003000100360168a22800300140008019002e28940068033137e004400d8963007201ac41e401b8016008a00cc7b100030004003c01b0ea90006002800b0022007c00b801d0002142c06b8937008e11240164001800a006400b80111f8e001c00e8021005600bc0f7802500021f0a012c01d00420674000815d004a356c3fd402f800a005c5cf8b7f005e2bb40938b2700fe0672017c0111f8d00ae12e8024803f001400580110b0a001c00b801d003e) (q (ReplayFast.packedGroup 2 0x4449a8789003226cc1f98589137a009c00989be800f000c005806280070004002800306e2009a001c0050036003c00b80030012001c01980110042003428580390082254a001c005000e00cc00b800f00060036005800c8007000c00d800f003a0024003803300be004428580410fda251c186805c8013) (ReplayFast.packedGroup 1 0x50002002c008803300061e244de893510f600644d98123021a001c1ba801d002a2694295830d00ca2c0c29c89be800f002c0198003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21866 : (runProg 6 (evenMask 217) (s21866,get4 s21866 0) p21866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h96 h99 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4977 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z992 u28 28),(R (R Z5732 u48 48) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u121 Z2119 121),Z3439⟩,⟨⟨Z269,(R (R Z5125 u84 84) u96 96),Z269,Z269⟩,⟨(R u90 Z1316 90),Z6817,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2332,Z3716⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z5269,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u65 Z1703 65),(R Z7270 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u99 Z2658 99),(R (R (R Z4163 u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5535 u48 48) u93 93) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R Z7588 u28 28),Z1899,Z1899⟩,(R u57 Z3021 57),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5006,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,Z5794,Z1102,Z1102⟩,(R Z2183 u122 122),Z3503⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1379,(R Z6861 u116 116),Z1379,Z1379⟩,(R u126 Z2384 126),Z3778⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5423 u93 93),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1749,(R Z7413 u28 28),Z1749,Z1749⟩,(R u117 Z2764 117),(R (R Z4485 u48 48) u112 112)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5598 u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1951,Z7634,Z1951,Z1951⟩,(R (R Z3093 u28 28) u64 64),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z6717,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2238,Z3574⟩,⟨⟨(R u7 Z338 7),(R Z5208 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1510 62),Z6973,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u57 Z2509 57),Z3854⟩,⟨⟨(R Z649 u93 93),Z5452,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u99 Z1805 99),Z7465,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u117 Z2863 117),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z877,(R (R (R Z5636 u48 48) u96 96) u112 112),Z877,Z877⟩,⟨(R u7 Z1997 7),(R Z7743 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z5096 u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1193,(R Z6791 u116 116),Z1193,Z1193⟩,Z2282,Z3641⟩,⟨⟨(R u71 Z370 71),(R Z5236 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7204,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2582,Z3879⟩,⟨⟨(R Z702 u94 94),(R (R Z5488 u48 48) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1837,Z7513,Z1837,Z1837⟩,(R u57 Z2946 57),(R Z4772 u76 76)⟩,⟨⟨Z958,(R (R Z5691 u48 48) u112 112),Z958,Z958⟩,⟨Z2057,Z7837,Z2057,Z2057⟩,Z3373,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4983 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1047 u53 53),Z5741,(R Z1047 u53 53),(R Z1047 u53 53)⟩,(R u121 Z2126 121),Z3447⟩,⟨⟨Z291,(R (R (R Z5131 u48 48) u84 84) u112 112),Z291,Z291⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6835,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R Z2345 u125 125),Z3733⟩,⟨⟨Z496,(R (R Z5278 u48 48) u112 112),Z496,Z496⟩,⟨Z1724,Z7289,Z1724,Z1724⟩,Z2669,Z4221⟩,⟨⟨Z754,(R (R (R Z5552 u48 48) u93 93) u112 112),Z754,Z754⟩,⟨(R u117 Z1905 117),(R Z7593 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5015,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5805,Z1114,Z1114⟩,(R Z2213 u35 35),Z3515⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,(R Z6879 u116 116),Z1391,Z1391⟩,Z2401,Z3784⟩,⟨⟨Z553,(R Z5429 u93 93),Z553,Z553⟩,⟨Z1753,(R Z7434 u28 28),Z1753,Z1753⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4532⟩,⟨⟨(R u1 Z828 1),(R Z5603 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1961,(R Z7683 u116 116),Z1961,Z1961⟩,(R (R Z3118 u116 116) u122 122),(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5063 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z6751,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2246,Z3591⟩,⟨⟨(R u7 Z342 7),Z5214,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1553,Z6988,Z1553,Z1553⟩,(R u121 Z2541 121),Z3861⟩,⟨⟨Z654,Z5458,Z654,Z654⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z7486 u116 116),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u120 Z2914 120),(R Z4743 u76 76)⟩,⟨⟨Z897,Z5657,Z897,Z897⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7763 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3318,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5104 u84 84) u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 Z1212 120),(R Z6796 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2292 u76 76),Z3665⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5241 u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7217 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3883⟩,⟨⟨(R u7 Z714 7),Z5497,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1846 99),(R (R Z7529 u28 28) u116 116),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u121 Z2956 121),(R Z4782 u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5708,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2069,(R Z7851 u116 116),Z2069,Z2069⟩,Z3382,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4989 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u93 93),Z5762,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R Z2159 u10 10),Z3469⟩,⟨⟨Z295,(R Z5138 u84 84),Z295,Z295⟩,⟨(R Z1363 u28 28),(R Z6843 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2354 62),Z3752⟩,⟨⟨Z512,(R (R Z5292 u48 48) u112 112),Z512,Z512⟩,⟨Z1734,Z7365,Z1734,Z1734⟩,Z2676,Z4324⟩,⟨⟨Z772,(R (R (R Z5566 u48 48) u93 93) u112 112),Z772,Z772⟩,⟨Z1925,Z7597,Z1925,Z1925⟩,(R u121 Z3047 121),(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5027,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5823,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u99 Z2223 99),Z3525⟩,⟨⟨(R u71 Z330 71),(R Z5166 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6903,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R Z2423 u48 48),Z3792⟩,⟨⟨Z599,(R Z5434 u96 96),Z599,Z599⟩,⟨Z1761,(R Z7447 u28 28),Z1761,Z1761⟩,Z2825,(R (R Z4624 u48 48) u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5611 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1974 u118 118),(R Z7703 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u62 Z3188 62),(R (R (R Z4884 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z161,(R Z5067 u84 84),Z161,Z161⟩,⟨(R u71 Z1167 71),(R Z6762 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2256,Z3613⟩,⟨⟨(R u71 Z362 71),(R Z5223 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u63 Z1560 63),Z7188,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 Z2548 121),Z3866⟩,⟨⟨(R Z675 u10 10),Z5471,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1829,Z7497,Z1829,Z1829⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R u90 Z910 90),Z5666,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7775,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3339,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5110 u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6804 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2308,Z3691⟩,⟨⟨(R u65 Z427 65),Z5248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z7239,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2620,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z722 7),(R (R Z5512 u93 93) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 Z1853 99),(R Z7562 u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u121 Z2963 121),(R Z4802 u76 76)⟩,⟨⟨Z974,Z5712,Z974,Z974⟩,Z2083,Z3388,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4996,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5774,Z1082,Z1082⟩,(R u74 Z2171 74),Z3475⟩,⟨⟨(R u7 Z310 7),(R Z5142 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1372,Z6852,Z1372,Z1372⟩,(R u62 Z2367 62),Z3757⟩,⟨⟨Z535,Z5301,Z535,Z535⟩,⟨Z1740,Z7407,Z1740,Z1740⟩,Z2686,(R (R (R Z4393 u48 48) u93 93) u112 112)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5575 u93 93),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1939,Z7627,Z1939,Z1939⟩,(R u121 Z3060 121),(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5034,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R (R Z5845 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u99 Z2230 99),Z3546⟩,⟨⟨Z334,(R (R (R Z5176 u48 48) u84 84) u112 112),Z334,Z334⟩,⟨(R Z1471 u61 61),Z6950,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R (R Z2450 u112 112) u127 127),Z3825⟩,⟨⟨Z632,(R Z5438 u96 96),Z632,Z632⟩,⟨(R u99 Z1793 99),(R (R Z7451 u28 28) u116 116),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u120 (R u117 Z2852 117) 120),(R (R Z4665 u48 48) u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z5626 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z7736 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4906 u84 84)⟩⟩,⟨⟨⟨Z165,(R Z5090 u84 84),Z165,Z165⟩,⟨(R u71 Z1174 71),(R Z6783 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2267 u48 48),Z3618⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1566 63),Z7193,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2572,Z3875⟩,⟨⟨(R u74 Z683 74),(R (R Z5481 u48 48) u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1833,Z7503,Z1833,Z1833⟩,(R u57 Z2939 57),(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z926,Z5674,Z926,Z926⟩,⟨(R Z2053 u56 56),(R Z7810 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3353,Z4929⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5119 u84 84) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6809,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2320 u61 61),Z3708⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z5260,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u65 Z1695 65),Z7260,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u99 Z2651 99),(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R u71 Z739 71),(R (R Z5516 u93 93) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1870 u116 116),(R Z7578 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4808 u76 76)⟩,⟨⟨Z982,(R (R Z5725 u48 48) u112 112),Z982,Z982⟩,(R u57 Z2095 57),Z3427,(R Z4969 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4979 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z995 u28 28),(R (R Z5733 u48 48) u112 112),(R Z995 u28 28),(R Z995 u28 28)⟩,(R u121 Z2121 121),Z3441⟩,⟨⟨Z270,(R Z5127 u84 84),Z270,Z270⟩,⟨(R u90 (R u74 Z1317 74) 90),Z6818,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,Z2336,Z3722⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z5270 u48 48) u112 112),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u65 Z1704 65),Z7271,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u99 Z2659 99),(R Z4168 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z5536 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1900 117),(R Z7589 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3022 57),(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5007,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5796 u48 48) u112 112),Z1103,Z1103⟩,Z2189,Z3505⟩,⟨⟨(R u71 Z318 71),(R Z5151 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,Z6874,Z1388,Z1388⟩,(R u126 Z2391 126),Z3780⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R (R Z5424 u48 48) u93 93) u112 112),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1750,Z7414,Z1750,Z1750⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4525 u48 48) u112 112)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5600 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1954,Z7639,Z1954,Z1954⟩,(R (R Z3094 u28 28) u64 64),(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5045,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1145 7),Z6719,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2242,Z3575⟩,⟨⟨(R u7 Z339 7),(R Z5209 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1515 62),Z6978,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u57 Z2516 57),Z3858⟩,⟨⟨(R Z650 u93 93),Z5454,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u99 Z1808 99),Z7483,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u117 Z2864 117),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R Z888 u26 26),(R Z5638 u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u71 Z2007 71),(R Z7744 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5097 u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1199,Z6793,Z1199,Z1199⟩,(R Z2289 u112 112),Z3653⟩,⟨⟨Z387,(R Z5237 u96 96),Z387,Z387⟩,⟨(R (R Z1605 u93 93) u127 127),Z7206,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2584,Z3880⟩,⟨⟨(R u7 Z707 7),(R (R Z5489 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1838,Z7518,Z1838,Z1838⟩,(R u57 Z2947 57),(R Z4774 u76 76)⟩,⟨⟨Z961,Z5693,Z961,Z961⟩,⟨(R u120 Z2059 120),Z7843,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3375,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R (R Z5754 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2128 121),Z3452⟩,⟨⟨Z292,(R Z5132 u84 84),Z292,Z292⟩,⟨Z1341,(R Z6837 u116 116),Z1341,Z1341⟩,(R Z2346 u125 125),Z3735⟩,⟨⟨Z499,(R (R Z5285 u48 48) u112 112),Z499,Z499⟩,⟨Z1726,Z7298,Z1726,Z1726⟩,Z2670,(R (R Z4225 u48 48) u112 112)⟩,⟨⟨Z758,(R Z5557 u93 93),Z758,Z758⟩,⟨(R u117 Z1914 117),(R Z7594 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3033 57),(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5019,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),(R (R Z5817 u48 48) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u99 Z2217 99),Z3519⟩,⟨⟨(R u71 Z324 71),(R Z5159 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,Z6880,Z1392,Z1392⟩,(R u63 Z2413 63),Z3786⟩,⟨⟨Z555,(R Z5431 u96 96),Z555,Z555⟩,⟨Z1754,Z7440,Z1754,Z1754⟩,(R u62 Z2789 62),(R (R Z4593 u48 48) u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z5606 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R Z7688 u28 28),Z1965,Z1965⟩,(R (R Z3119 u116 116) u122 122),(R Z4878 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5064 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z6753,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2250,Z3593⟩,⟨⟨(R u7 Z343 7),(R (R Z5215 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1554,(R Z6990 u116 116),Z1554,Z1554⟩,(R u121 Z2542 121),Z3862⟩,⟨⟨Z656,Z5465,Z656,Z656⟩,⟨(R u99 (R Z1816 u67 67) 99),Z7490,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u120 Z2924 120),(R (R (R Z4744 u48 48) u76 76) u112 112)⟩,⟨⟨(R u90 Z899 90),Z5658,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2018 71),(R (R Z7764 u28 28) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5106 u84 84) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1224 120),Z6797,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2293 u76 76) u112 112),Z3677⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5242 u96 96),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7223,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2611 u118 118) u122 122),Z3885⟩,⟨⟨(R u7 Z716 7),(R (R Z5509 u93 93) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1848 99),Z7535,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2957 121),(R (R Z4799 u76 76) u93 93)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5709,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u120 Z2072 120),Z3384,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4991,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R Z5768 u48 48) u112 112),Z1076,Z1076⟩,(R Z2161 u10 10),Z3470⟩,⟨⟨Z296,(R Z5139 u84 84),Z296,Z296⟩,⟨(R Z1364 u28 28),(R Z6844 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 Z2356 62),Z3753⟩,⟨⟨Z514,(R (R Z5293 u48 48) u112 112),Z514,Z514⟩,⟨Z1735,(R Z7393 u116 116),Z1735,Z1735⟩,Z2680,(R (R Z4341 u48 48) u112 112)⟩,⟨⟨(R Z780 u48 48),(R (R (R Z5567 u48 48) u93 93) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1928,Z7600,Z1928,Z1928⟩,(R u121 Z3048 121),(R Z4850 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5029 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5826,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u99 Z2224 99),Z3528⟩,⟨⟨(R u71 Z331 71),(R Z5170 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,Z6905,Z1461,Z1461⟩,Z2438,Z3818⟩,⟨⟨Z609,(R Z5435 u96 96),Z609,Z609⟩,⟨Z1762,(R Z7448 u28 28),Z1762,Z1762⟩,(R u63 Z2842 63),(R (R Z4649 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u118 118),(R Z7728 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u62 Z3191 62),(R (R (R Z4887 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z5071 u84 84),Z162,Z162⟩,⟨(R u71 Z1169 71),Z6779,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2257,Z3614⟩,⟨⟨(R u71 Z363 71),(R Z5224 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1562 63),Z7189,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u121 (R u117 Z2550 117) 121),Z3868⟩,⟨⟨(R Z677 u10 10),(R (R Z5474 u48 48) u112 112),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1830,Z7498,Z1830,Z1830⟩,(R u120 (R Z2928 u118 118) 120),(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R Z913 u84 84),Z5667,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),(R Z7789 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5113 u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1253 57),Z6805,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2310,Z3692⟩,⟨⟨(R u65 Z428 65),(R (R Z5251 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z7244,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R Z2634 u35 35),(R Z4028 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5513 u93 93) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1855,(R Z7564 u116 116),Z1855,Z1855⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4805 u76 76)⟩,⟨⟨Z976,Z5715,Z976,Z976⟩,(R u57 Z2086 57),Z3390,(R (R Z4966 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5000,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5777,Z1088,Z1088⟩,(R u74 Z2175 74),Z3489⟩,⟨⟨(R u7 Z314 7),(R Z5143 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1373,(R Z6854 u116 116),Z1373,Z1373⟩,(R u62 Z2368 62),Z3763⟩,⟨⟨Z538,(R Z5419 u93 93),Z538,Z538⟩,⟨Z1741,Z7408,Z1741,Z1741⟩,(R u117 Z2757 117),(R (R (R Z4395 u48 48) u93 93) u112 112)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1940,(R Z7628 u116 116),Z1940,Z1940⟩,(R Z3069 u127 127),(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5036 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z5855,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u99 Z2232 99),Z3547⟩,⟨⟨(R u7 Z335 7),(R Z5178 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1473 u61 61),Z6955,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R Z2451 u112 112) u127 127),Z3830⟩,⟨⟨Z638,(R Z5441 u96 96),Z638,Z638⟩,⟨(R u99 Z1794 99),Z7453,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z4667 u48 48) u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z5627 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z7737 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3202 126),(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨Z166,(R Z5093 u84 84),Z166,Z166⟩,⟨(R u71 Z1175 71),Z6784,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2270,Z3619⟩,⟨⟨(R u71 Z367 71),(R Z5229 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z7194,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,Z2576,Z3876⟩,⟨⟨(R u74 Z689 74),Z5482,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1834,Z7508,Z1834,Z1834⟩,(R u57 Z2940 57),(R Z4769 u76 76)⟩,⟨⟨Z938,(R (R Z5680 u48 48) u112 112),Z938,Z938⟩,⟨(R (R Z2054 u48 48) u56 56),Z7812,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3355,(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6814,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2323,Z3710⟩,⟨⟨(R u74 Z473 74),(R (R Z5261 u48 48) u112 112),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7261,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u99 Z2655 99),Z4113⟩,⟨⟨(R u71 Z740 71),(R (R Z5519 u93 93) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,Z7579,Z1871,Z1871⟩,Z3018,(R Z4811 u76 76)⟩,⟨⟨Z983,Z5726,Z983,Z983⟩,(R u121 Z2112 121),Z3430,(R Z4971 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4980 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5736 u48 48) u112 112),Z1023,Z1023⟩,(R u121 Z2123 121),Z3443⟩,⟨⟨Z289,(R Z5128 u84 84),Z289,Z289⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z6829 u28 28),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,(R Z2342 u125 125),Z3727⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5275,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1712,(R Z7285 u116 116),Z1712,Z1712⟩,(R Z2661 u116 116),(R Z4172 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5544 u48 48) u93 93) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R Z7591 u28 28),Z1902,Z1902⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4826 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5010,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R (R Z5797 u48 48) u112 112),Z1105,Z1105⟩,Z2196,Z3506⟩,⟨⟨(R u71 Z320 71),(R Z5152 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R Z6876 u116 116),Z1389,Z1389⟩,(R u126 Z2393 126),Z3782⟩,⟨⟨(R Z545 u67 67),(R Z5425 u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1751,Z7419,Z1751,Z1751⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4527 u48 48) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,(R Z7641 u116 116),Z1955,Z1955⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4869 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5060 u84 84) u96 96),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1146 7),Z6720,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2244,Z3579⟩,⟨⟨(R u7 Z340 7),Z5210,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1516 62),(R Z6980 u116 116),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u121 Z2535 121),Z3859⟩,⟨⟨(R Z651 u93 93),Z5456,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z7484 u116 116),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u120 Z2912 120),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R Z890 u26 26),Z5655,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z7746 u28 28) u116 116),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5100 u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1203,Z6794,Z1203,Z1203⟩,(R (R Z2290 u76 76) u112 112),Z3661⟩,⟨⟨(R u1 Z398 1),(R Z5239 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z7211,Z1614,Z1614⟩,Z2586,Z3881⟩,⟨⟨(R u7 Z710 7),(R (R Z5492 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1844,(R Z7520 u116 116),Z1844,Z1844⟩,(R (R u57 Z2948 57) u61 61),(R Z4776 u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5696,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u120 Z2062 120),(R Z7844 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3376,(R Z4953 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4985 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5759,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2136,Z3454⟩,⟨⟨Z293,(R Z5133 u84 84),Z293,Z293⟩,⟨Z1358,(R Z6839 u28 28),Z1358,Z1358⟩,(R Z2347 u125 125),Z3739⟩,⟨⟨Z503,Z5286,Z503,Z503⟩,⟨Z1729,(R Z7322 u28 28),Z1729,Z1729⟩,Z2674,Z4232⟩,⟨⟨Z761,(R (R (R Z5559 u48 48) u93 93) u112 112),Z761,Z761⟩,⟨Z1919,(R (R Z7595 u28 28) u116 116),Z1919,Z1919⟩,(R u57 Z3034 57),(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5021,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5818 u48 48) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u99 Z2220 99),Z3521⟩,⟨⟨(R u71 Z325 71),(R Z5163 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,(R Z6881 u116 116),Z1393,Z1393⟩,(R u63 Z2415 63),Z3787⟩,⟨⟨Z564,(R Z5432 u96 96),Z564,Z564⟩,⟨Z1759,(R Z7444 u28 28),Z1759,Z1759⟩,(R u62 Z2790 62),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5609 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1971 u118 118),(R (R Z7695 u28 28) u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z3121 u116 116) u122 122),(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5065 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6754 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2251,Z3595⟩,⟨⟨(R u7 Z344 7),Z5216,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 Z1557 63),(R Z6992 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 (R u117 Z2544 117) 121),Z3863⟩,⟨⟨Z660,(R (R Z5466 u48 48) u112 112),Z660,Z660⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z7491 u28 28),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u90 Z907 90),Z5661,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u71 Z2019 71),Z7772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3333,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6802,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R Z2294 u76 76) u112 112),Z3689⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5245 u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7225 u116 116),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3886⟩,⟨⟨(R u7 Z719 7),(R (R Z5510 u93 93) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1849 99),(R Z7537 u116 116),(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u121 Z2961 121),(R (R Z4800 u76 76) u96 96)⟩,⟨⟨Z971,(R (R Z5710 u48 48) u112 112),Z971,Z971⟩,(R u120 Z2075 120),Z3385,(R (R Z4959 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4994,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R Z5769 u48 48) u112 112),Z1077,Z1077⟩,(R Z2162 u10 10),Z3471⟩,⟨⟨Z298,(R Z5140 u84 84),Z298,Z298⟩,⟨(R Z1366 u28 28),(R (R Z6846 u28 28) u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u62 Z2358 62),Z3754⟩,⟨⟨Z515,(R (R Z5296 u48 48) u112 112),Z515,Z515⟩,⟨Z1738,Z7398,Z1738,Z1738⟩,Z2681,(R (R Z4343 u48 48) u112 112)⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5570 u48 48) u93 93) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1931,Z7601,Z1931,Z1931⟩,(R u121 Z3058 121),(R (R (R Z4852 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5030,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R Z5838 u48 48) u112 112),Z1129,Z1129⟩,(R u99 Z2226 99),Z3531⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1469 u61 61),Z6906,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2448 u112 112) u127 127),Z3823⟩,⟨⟨Z621,(R (R (R Z5436 u48 48) u96 96) u112 112),Z621,Z621⟩,⟨Z1763,(R Z7449 u28 28),Z1763,Z1763⟩,(R u63 Z2843 63),(R (R Z4653 u48 48) u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z5619 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1976 u118 118),(R Z7733 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u62 Z3192 62),(R Z4889 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z5088 u84 84) u93 93),Z163,Z163⟩,⟨(R u71 Z1171 71),Z6780,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2258,Z3615⟩,⟨⟨(R u71 Z364 71),(R Z5225 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1563 63),Z7191,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u121 (R u117 Z2551 117) 121),Z3873⟩,⟨⟨(R Z678 u10 10),Z5475,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1831,(R Z7499 u116 116),Z1831,Z1831⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112)⟩,⟨⟨Z917,Z5670,Z917,Z917⟩,⟨Z2030,(R Z7792 u116 116),Z2030,Z2030⟩,Z3351,Z4925⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5115 u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1254 57),Z6807,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2316 u61 61),Z3696⟩,⟨⟨(R u65 Z430 65),Z5252,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z7248 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2635,(R Z4044 u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5514 u48 48) u93 93) u96 96) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1859,(R Z7566 u116 116),Z1859,Z1859⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4806 u48 48) u76 76) u112 112)⟩,⟨⟨Z977,Z5717,Z977,Z977⟩,(R u57 Z2089 57),Z3422,(R Z4967 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5004,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R (R Z5789 u48 48) u112 112),Z1090,Z1090⟩,(R u74 Z2177 74),Z3500⟩,⟨⟨(R u7 Z315 7),(R Z5148 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1375,Z6858,Z1375,Z1375⟩,(R u126 Z2380 126),Z3775⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5420 u93 93),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1744,(R Z7409 u116 116),Z1744,Z1744⟩,(R u117 Z2758 117),(R (R (R Z4396 u48 48) u93 93) u112 112)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5592 u96 96),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1942,(R Z7630 u116 116),Z1942,Z1942⟩,Z3071,(R (R (R Z4861 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5037 u48 48) u112 112),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1139 7),(R Z6309 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u99 Z2233 99),Z3550⟩,⟨⟨(R u7 Z336 7),(R Z5181 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1504 62),(R Z6957 u116 116),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2452 u112 112) u127 127),Z3835⟩,⟨⟨(R Z646 u93 93),Z5443,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 Z1796 99),Z7457,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z4668 u48 48) u112 112)⟩,⟨⟨Z859,(R (R (R Z5632 u48 48) u96 96) u112 112),Z859,Z859⟩,⟨(R u7 Z1992 7),(R Z7738 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R Z4908 u84 84) u96 96)⟩⟩,⟨⟨⟨Z180,(R Z5094 u84 84),Z180,Z180⟩,⟨Z1182,Z6785,Z1182,Z1182⟩,Z2271,Z3620⟩,⟨⟨(R u71 Z368 71),(R Z5233 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z7200 u116 116),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,Z2579,Z3877⟩,⟨⟨(R u74 Z691 74),Z5483,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1835,(R Z7510 u116 116),Z1835,Z1835⟩,(R u57 Z2941 57),(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z940,(R (R Z5687 u48 48) u112 112),Z940,Z940⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z7813 u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3357,Z4931⟩⟩,⟨⟨⟨Z267,(R (R Z5121 u84 84) u96 96),Z267,Z267⟩,⟨(R u121 Z1276 121),Z6815,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2326,Z3713⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5263,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z7263 u116 116),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u99 Z2656 99),(R Z4124 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5525 u48 48) u93 93) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,Z7584,Z1893,Z1893⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨Z986,Z5727,Z986,Z986⟩,(R u121 Z2115 121),Z3434,(R (R (R Z4972 u48 48) u93 93) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4981 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u53 53),Z5738,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u121 Z2125 121),Z3446⟩,⟨⟨Z290,(R Z5129 u84 84),Z290,Z290⟩,⟨(R u90 (R u74 Z1328 74) 90),Z6830,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,(R Z2344 u125 125),Z3732⟩,⟨⟨Z493,Z5277,Z493,Z493⟩,⟨Z1723,(R Z7288 u116 116),Z1723,Z1723⟩,Z2668,(R Z4184 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5549 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1903 117),(R Z7592 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4830 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5014 u48 48) u112 112),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1108,(R (R Z5800 u48 48) u112 112),Z1108,Z1108⟩,Z2212,Z3509⟩,⟨⟨(R u71 Z321 71),(R Z5155 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,Z6878,Z1390,Z1390⟩,(R u126 Z2394 126),Z3783⟩,⟨⟨Z551,(R Z5426 u93 93),Z551,Z551⟩,⟨Z1752,(R Z7421 u116 116),Z1752,Z1752⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z5602 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,(R Z7643 u28 28),Z1957,Z1957⟩,Z3107,(R (R (R Z4876 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5062 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z6750,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2245,Z3589⟩,⟨⟨(R u7 Z341 7),Z5211,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1520 62),Z6983,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 (R u117 Z2538 117) 121),Z3860⟩,⟨⟨Z652,(R (R Z5457 u48 48) u112 112),Z652,Z652⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7485,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u120 Z2913 120),(R Z4741 u76 76)⟩,⟨⟨(R u90 Z895 90),(R (R Z5656 u48 48) u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u71 Z2012 71),(R (R Z7761 u28 28) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u120 Z3301 120) 126),(R (R (R Z4914 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z5102 u84 84) u93 93) u96 96),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1205 u56 56),Z6795,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2291 u76 76) u112 112),Z3663⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7213 u116 116),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3882⟩,⟨⟨(R u7 Z713 7),Z5494,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 Z1845 99),(R Z7522 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z2955 121),(R (R (R Z4777 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5700,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u120 Z2068 120),(R Z7849 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3380,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4986 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1062 117),(R (R Z5761 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2157,Z3456⟩,⟨⟨Z294,(R Z5136 u84 84),Z294,Z294⟩,⟨(R Z1362 u28 28),(R Z6840 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2348,Z3750⟩,⟨⟨Z509,Z5287,Z509,Z509⟩,⟨Z1732,(R Z7353 u28 28),Z1732,Z1732⟩,Z2675,Z4248⟩,⟨⟨Z770,(R Z5560 u93 93),Z770,Z770⟩,⟨Z1924,(R Z7596 u28 28),Z1924,Z1924⟩,(R u121 Z3046 121),(R (R (R Z4842 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5022 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5821 u48 48) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2222,Z3522⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1424 90),(R Z6883 u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u63 Z2417 63),Z3789⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z5433 u96 96),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1760,(R Z7445 u28 28),Z1760,Z1760⟩,(R u62 Z2792 62),(R (R Z4623 u48 48) u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1973 u118 118),Z7701,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z3123 u116 116) u122 122),(R (R (R Z4883 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5066 u48 48) u84 84) u112 112),Z141,Z141⟩,⟨(R u71 Z1165 71),Z6755,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2252,Z3596⟩,⟨⟨(R u71 Z361 71),(R (R Z5222 u93 93) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1558,(R Z6996 u28 28),Z1558,Z1558⟩,(R u121 Z2547 121),Z3864⟩,⟨⟨Z667,Z5467,Z667,Z667⟩,⟨Z1818,Z7492,Z1818,Z1818⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z4756 u76 76) u84 84)⟩,⟨⟨(R u90 Z908 90),(R (R Z5665 u48 48) u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7774 u116 116),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3337,Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5109 u84 84) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z6803,Z1235,Z1235⟩,Z2295,Z3690⟩,⟨⟨(R u65 Z424 65),Z5247,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,Z7227,Z1659,Z1659⟩,Z2613,(R (R Z3997 u76 76) u96 96)⟩,⟨⟨(R u7 Z720 7),(R (R Z5511 u93 93) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1851 99),Z7561,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u121 Z2962 121),(R Z4801 u76 76)⟩,⟨⟨Z973,Z5711,Z973,Z973⟩,(R Z2078 u112 112),Z3386,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4995 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5772 u48 48) u112 112),Z1079,Z1079⟩,(R u74 Z2166 74),Z3472⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1370,Z6848,Z1370,Z1370⟩,(R u62 Z2365 62),Z3756⟩,⟨⟨Z518,Z5298,Z518,Z518⟩,⟨Z1739,Z7400,Z1739,Z1739⟩,Z2682,(R Z4380 u93 93)⟩,⟨⟨(R Z783 u48 48),(R Z5572 u93 93),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1937,(R Z7603 u116 116),Z1937,Z1937⟩,(R u121 Z3059 121),(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5031,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1132 7),(R (R Z5841 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2228,Z3545⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1470 u61 61),(R Z6936 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2449 u112 112),Z3824⟩,⟨⟨Z629,(R Z5437 u96 96),Z629,Z629⟩,⟨Z1764,(R Z7450 u28 28),Z1764,Z1764⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),(R Z7735 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z3193 62),(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5089 u84 84) u96 96),Z164,Z164⟩,⟨(R u71 Z1172 71),Z6782,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2262,Z3616⟩,⟨⟨(R u71 Z365 71),(R Z5227 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1564,(R Z7192 u28 28),Z1564,Z1564⟩,Z2560,Z3874⟩,⟨⟨(R u74 Z679 74),Z5479,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1832,Z7500,Z1832,Z1832⟩,(R u57 Z2936 57),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z919,(R (R Z5673 u48 48) u112 112),Z919,Z919⟩,⟨(R Z2052 u48 48),Z7808,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3352,Z4926⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5117 u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6808 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2318 u61 61),Z3707⟩,⟨⟨(R u65 Z431 65),Z5256,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R Z7253 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2637 u35 35),Z4056⟩,⟨⟨(R u71 Z736 71),(R (R Z5515 u93 93) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1862,(R Z7568 u28 28),Z1862,Z1862⟩,(R u62 (R u57 Z2970 57) 62),(R Z4807 u76 76)⟩,⟨⟨Z980,(R (R Z5718 u48 48) u112 112),Z980,Z980⟩,(R u57 Z2093 57),Z3425,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5005 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,Z5790,Z1101,Z1101⟩,(R u74 Z2180 74),Z3501⟩,⟨⟨(R u7 Z316 7),(R Z5149 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1377,Z6859,Z1377,Z1377⟩,(R u126 Z2382 126),Z3776⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5422 u93 93),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1746,Z7412,Z1746,Z1746⟩,(R u117 Z2761 117),(R (R (R Z4443 u48 48) u96 96) u112 112)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5596 u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1949,(R Z7632 u116 116),Z1949,Z1949⟩,(R Z3092 u64 64),(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5040 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z6409 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u99 Z2235 99),Z3572⟩,⟨⟨(R u7 Z337 7),(R Z5185 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1509 62),(R Z6961 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2507,Z3841⟩,⟨⟨Z647,(R (R Z5447 u48 48) u112 112),Z647,Z647⟩,⟨(R u99 Z1799 99),Z7464,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u120 Z2857 120),Z4676⟩,⟨⟨Z864,(R (R (R Z5633 u48 48) u96 96) u112 112),Z864,Z864⟩,⟨(R u7 Z1993 7),(R (R Z7739 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z3231 63),(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z5095 u48 48) u84 84) u112 112),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1187,Z6790,Z1187,Z1187⟩,Z2276,Z3633⟩,⟨⟨(R u71 Z369 71),(R Z5235 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z7203,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2581,Z3878⟩,⟨⟨(R u74 Z696 74),Z5486,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1836,(R Z7512 u28 28),Z1836,Z1836⟩,(R u57 Z2945 57),(R (R Z4771 u76 76) u96 96)⟩,⟨⟨Z943,(R (R Z5688 u48 48) u112 112),Z943,Z943⟩,⟨(R (R Z2056 u48 48) u56 56),Z7814,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3359,Z4932⟩⟩,⟨⟨⟨Z268,(R (R Z5122 u84 84) u96 96),Z268,Z268⟩,⟨(R u121 Z1277 121),(R Z6816 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2330,Z3715⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5266,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7268,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2657,(R (R (R Z4161 u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z5526 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1894 u53 53),(R Z7586 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z3020 57),(R (R Z4815 u76 76) u93 93)⟩,⟨⟨Z989,Z5730,Z989,Z989⟩,(R u121 Z2117 121),Z3437,(R Z4973 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21866 ok21866)
