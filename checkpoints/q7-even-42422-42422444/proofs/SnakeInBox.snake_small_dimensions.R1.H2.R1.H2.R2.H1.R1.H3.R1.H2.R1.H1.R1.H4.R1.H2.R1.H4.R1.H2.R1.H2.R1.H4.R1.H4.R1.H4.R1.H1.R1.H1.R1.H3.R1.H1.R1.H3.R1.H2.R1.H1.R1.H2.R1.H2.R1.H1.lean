import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s33759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 936849888971980842) (lf 90117)) (node (lf 125905692565667) (lf 1053944574500093976) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 8633977048683239768122) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121098345) (lf 7231790286609372577804) (lf 8121098345) (lf 8121098345))) (node (node (lf 1138699) (lf 131950724382744) (lf 936853183077679166) (lf 1138699)) (node (lf 1433647) (lf 837755296893321244) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 9150566955237920948296) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 675621314945531924) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 900819990092513334) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 8412634126500250615852) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 855777395541000234) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 6272631657866327261206) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 1117009264881107028) (lf 1286173) (lf 1286173)) (node (lf 1144019321196298398) (lf 1144030865665278036) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 12913288357932668928030) (lf 972868788104249352) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3506491) (lf 7010510435711887654948) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3506553) (lf 7674728336952530599984) (lf 1597575)) (node (lf 11879637157) (lf 1117002666804314136) (lf 11879637157) (lf 11879637157)) (node (lf 119310502109321) (lf 9150639005135377612858) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411765419) (lf 6272586616372495335436) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112710479126669) (lf 900805696709787676) (lf 1071964470836527172) (lf 112710479126669)) (node (lf 12819226795) (lf 9150485866255372320796) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 8855392030659290234956) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 7674593213570546450452) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 1116994971498381370) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 900819993112412214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564352151) (lf 630578721601978376) (lf 14564352151) (lf 14564352151)) (node (lf 3293455) (lf 972874286601994262) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1144039659006836836) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1144042960293183594) (lf 15235342531) (lf 15235342531)) (node (lf 17114587343) (lf 792708308187611144) (lf 17114587343) (lf 17114587343)) (node (lf 3457353) (lf 7305793448880598712356) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 891820490707484740) (lf 2483200005)) (node (lf 1400875) (lf 1117015860944044056) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 1117009263874179136) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735787) (lf 7305676342096147333132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433745) (lf 918828891043889196) (lf 999913473465630800) (lf 1433745)) (node (lf 16174686353) (lf 9372062967922403770396) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595533) (lf 9150611997831264501844) (lf 132505178595533) (lf 132505178595533)) (node (lf 206716307161204) (lf 936849887495585812) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856606773254) (lf 136348502523968) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824107) (lf 109963242963008) (lf 12550824107) (lf 12550824107)) (node (lf 1108004269683425430) (lf 7231799291609604079624) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293467) (lf 891795196571336726) (lf 3293467) (lf 3293467))) (node (node (lf 6509797401) (lf 1116978477548142616) (lf 6509797401) (lf 6509797401)) (node (lf 117111478853827) (lf 7822320307239519846454) (lf 117111478853827) (lf 117111478853827)) (node (lf 811043) (lf 855758702970912776) (lf 811043) (lf 811043)) (node (lf 3359067) (lf 8781442903887011250214) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 9060220952) (lf 14497022056) (lf 188423)) (node (lf 8633913991695749628042) (lf 837768497206870044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104460) (lf 8265060189303468556360) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 882782499758440460) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 116560313278548) (lf 5435957261) (lf 5435957261)) (node (lf 12148170917) (lf 7379535393577343860780) (lf 12148170917) (lf 12148170917)) (node (lf 8855446076609906966672) (lf 9150639026026098540640) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203773386943) (lf 8191246162823429537812) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85231410240267290920763402) (lf 1080973871060746312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 1080973873812209736) (lf 35738356211759) (lf 35738356211759)) (node (lf 50033349713947) (lf 693629116385280008) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 891813891624452122) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 116560312827928) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 9371972910223507357750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369781412) (lf 909801898499457032) (lf 15369781412) (lf 15369781412)) (node (lf 3514795) (lf 8191246172719034187814) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 7453367404769078444074) (lf 155659)) (node (lf 12148056197) (lf 116553870213144) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 8412634134196832010298) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 972858892767887372) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 614411) (lf 139647305891864) (lf 1071975471321563198) (lf 614411)) (node (lf 7449485359) (lf 900805692213428252) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 9371954905720602493000) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7010456383720266088468) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1144014370239397942) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 9150539918246993887276) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308434414017740820) (lf 1071961172771455038) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260681) (lf 7305649325995941199894) (lf 3260681) (lf 3260681))) (node (node (lf 1946329101) (lf 1080983766396960858) (lf 1946329101) (lf 1946329101)) (node (lf 4362592305) (lf 1144034164200161370) (lf 4362592305) (lf 4362592305)) (node (lf 140202833862875) (lf 6494019600652427411464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309887) (lf 7231889378995314442276) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3375485) (lf 891809490222497840) (lf 1335443)) (node (lf 11879637129) (lf 1026932871938015256) (lf 11879637129) (lf 11879637129)) (node (lf 972888033719779464) (lf 954873077803057216) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130857655943338) (lf 7305604284502109274124) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 8191291226307494019142) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 9150539909450900865052) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 8634103159368411021388) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040503) (lf 7305676346494193844244) (lf 1040503) (lf 1040503))) (node (node (lf 117108525670533) (lf 109960491499584) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 1026920782679015478) (lf 16711622837) (lf 16711622837)) (node (lf 16577667271) (lf 828743704423596040) (lf 16577667271) (lf 16577667271)) (node (lf 3227925) (lf 936849887629803542) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1117024658312331376) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 7822257256844736544822) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 891813890416492552) (lf 6510338129) (lf 6510338129)) (node (lf 3342667) (lf 972886382169604132) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 9060220939) (lf 909835988728627270) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1144039658134208536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 1053965465221333056) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735727) (lf 828759097855049740) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695883) (lf 1053936880133685292) (lf 1071978764487688286) (lf 1695883)) (node (lf 12282405043) (lf 918833291573428268) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 9371999948313946046548) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712122552) (lf 7674701299961603538964) (lf 16712122552) (lf 16712122552))) (node (node (lf 12282224791) (lf 918844284475113544) (lf 12282224791) (lf 12282224791)) (node (lf 855786745484361882) (lf 123157382692928) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 972859992011096072) (lf 14564368585) (lf 14564368585)) (node (lf 3211553) (lf 999881587628425238) (lf 3211553) (lf 3211553))) (node (node (lf 6509764625) (lf 837764092583575576) (lf 6509764625) (lf 6509764625)) (node (lf 125908377182403) (lf 8855337975369133785142) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 3490139) (lf 118759605190694) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 112159246352408) (lf 7305793463174249873470) (lf 1237127)) (node (lf 24741897609229) (lf 954862087518715932) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9150503904843137646664) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792661942320) (lf 936825695286984716) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 401425) (lf 123157383045216) (lf 401425) (lf 401425)) (node (lf 12416622741) (lf 954857684640202796) (lf 12416622741) (lf 12416622741)) (node (lf 6107603027) (lf 9150639028225121796196) (lf 6107603027) (lf 6107603027)) (node (lf 140203706269886) (lf 909808495569223700) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407194837147) (lf 1117002668079775816) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 1008918478797406284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558295504352788506) (lf 7010501413119470108680) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522861) (lf 7674701303260138422298) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 128654940913688) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 9372062982216054931510) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047241799) (lf 118756383457288) (lf 7047241799) (lf 7047241799)) (node (lf 3457381) (lf 936839988938145830) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 891806191687614506) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 136347495432216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 9150539925943575281722) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 5682272791614206427148) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 98966515712011) (lf 891820485338775620) (lf 1663115)) (node (lf 4228243495) (lf 1053928081825726492) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 9371972920119112007752) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 972862191839690772) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 900822189384204346) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 5682227753418909384712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 6494019608349008805910) (lf 3195149) (lf 3195149))) (node (node (lf 10537312397) (lf 1117015861950873696) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 1117015864970772576) (lf 5033730115) (lf 5033730115)) (node (lf 15101321375) (lf 7453250292487068925960) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 7010555471708161441828) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3473789) (lf 882809992917844030) (lf 1089541)) (node (lf 12416491657) (lf 1026937269984591896) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 1053952271081603136) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211051) (lf 828752500785184780) (lf 7584211051) (lf 7584211051))) (node (node (lf 647185) (lf 1116978478823964700) (lf 118760544206918) (lf 647185)) (node (lf 62126769446929) (lf 8855446047466539712540) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 9150639015030982262860) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040055) (lf 828759098391920660) (lf 2040055) (lf 2040055))) (node (node (lf 954848892909928580) (lf 119855827861568) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1144014372990861366) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005335) (lf 7674512142180183867400) (lf 14967005335) (lf 14967005335)) (node (lf 3227927) (lf 7305766419586253045782) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 98966515712024) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021443) (lf 900819985864589366) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101313240) (lf 999900281473581064) (lf 15101313240) (lf 15101313240)) (node (lf 3178833) (lf 999917875538673700) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 94567060045848) (lf 936859785516154954) (lf 11074117765)) (node (lf 102816082649251) (lf 1144050653250650136) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058123378647646346) (lf 1117018059967332416) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144046262788374702) (lf 8781442889593360089100) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1433759) (lf 102266662117434) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 1053941280394788908) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579089) (lf 8412724223781565628506) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089087) (lf 7305793440084505690132) (lf 2089087) (lf 2089087))) (node (node (lf 1677910025) (lf 954873081494143048) (lf 1677910025) (lf 1677910025)) (node (lf 1482925) (lf 136351522422848) (lf 1482925) (lf 1482925)) (node (lf 16711885001) (lf 6125012661583527231496) (lf 16711885001) (lf 16711885001)) (node (lf 3227941) (lf 972867689800564762) (lf 3227941) (lf 3227941))) (node (node (lf 10625756948515482959888) (lf 1080958476085461016) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 125908377215173) (lf 9150503894947532996662) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 7453340380972290916390) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9739988966106397196292) (lf 119856096296984) (lf 8781532989073698357310) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 1053941279321047068) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 8412670170690432434248) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175186096) (lf 6272568606372032331796) (lf 16175186096) (lf 16175186096))) (node (node (lf 11879456909) (lf 131953476067440) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 9150666053121420951658) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 118757188763668) (lf 3252619) (lf 3252619))) (node (node (lf 120407194820755) (lf 1053954472319729740) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309471) (lf 1117004869854494796) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060489244826) (lf 6272640657369000624136) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260721) (lf 882790196339834906) (lf 3260721) (lf 3260721))) (node (node (lf 8338730055520019054755) (lf 837769590141796376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512067) (lf 1026922976333267002) (lf 13490512067) (lf 13490512067)) (node (lf 7047012391) (lf 5534689831825006821388) (lf 7047012391) (lf 7047012391)) (node (lf 3359083) (lf 8781650069469870669862) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 118758665158698) (lf 1335429)) (node (lf 10846928735012479320070) (lf 981894675969933336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 9371954898024021098554) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630363545428901930) (lf 828744804203675660) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 80999653353768227677749252) (lf 837755301926486044) (lf 8191291225207982391364) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8043681221830785957916) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 9150666034429723279432) (lf 14966972619) (lf 14966972619)) (node (lf 135255098540210) (lf 828752501322055700) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1220629) (lf 1008908580441292858) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9150666019036560490540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972894631594852500) (lf 6493884492663606050824) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162383) (lf 7453250300183650320406) (lf 3162383) (lf 3162383))) (node (node (lf 253975) (lf 1080989264223535204) (lf 253975) (lf 253975)) (node (lf 14161584323) (lf 1117018063994028132) (lf 14161584323) (lf 14161584323)) (node (lf 17114587355) (lf 8781415865796572561416) (lf 17114587355) (lf 17114587355)) (node (lf 3162439) (lf 8781442902787499622436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 118760007991358) (lf 4630585349)) (node (lf 96768164659336) (lf 1117012562409111576) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291233317385788735498) (lf 1026932871938015296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 7010510422517748121612) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723245044590002182) (lf 819749699509993516) (lf 1071965570348154950) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 9150611967044938924060) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 9150593983432754987092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 972874286467776532) (lf 2023607) (lf 2023607))) (node (node (lf 954862087519248516) (lf 125353654517824) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371814563866) (lf 1008908583192756282) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577519767) (lf 5682272789415183171592) (lf 16577519767) (lf 16577519767)) (node (lf 3162395) (lf 882787997316579350) (lf 3162395) (lf 3162395))) (node (node (lf 2080612377) (lf 981870486713761816) (lf 2080612377) (lf 2080612377)) (node (lf 55531042086981) (lf 1053942375476887606) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 7453340364479616499720) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7231889380094826070054) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 100064618266648) (lf 999913478834339920) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 8264916049926136627228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1117024657037197376) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712696787118) (lf 118759604977676) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1187857) (lf 109963243479112) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 7527091331768779194412) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 9372063002007264231514) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884563509310) (lf 882786897804951572) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 32437539397651) (lf 1026930675263766600) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 981894682009878600) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 7305604282303086018568) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260711) (lf 7305676349792728727578) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 102266661453848) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 8412724203990356328502) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604253569890156580) (lf 8191246156226359771144) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408225) (lf 882796793409601574) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9731907717) (lf 125353654517784) (lf 8781541996272953114686) (lf 9731907717)) (node (lf 97318390243469) (lf 6863008536317934354460) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8265123239698251857992) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 7453160227091591118868) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 139650057461886) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 8855337969871575646252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794259) (lf 891787500862357512) (lf 1794259) (lf 1794259)) (node (lf 3449251) (lf 828747003898052630) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 1026937272601968724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551833775) (lf 1026937275353432148) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 972888580521803802) (lf 3359035) (lf 3359035))) (node (node (lf 1315075282931302404) (lf 1116992771199516696) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 13208400242011785445414) (lf 6272559594774731063308) (lf 13208400242011785445414) (lf 13208400242011785445414)) (node (lf 3162479) (lf 792726999885283370) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 118759605223466) (lf 155653)) (node (lf 125906229436579) (lf 1116994970222805016) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 8855337977568157040698) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 7305577262904345001996) (lf 7584161865) (lf 7584161865))) (node (node (lf 106507) (lf 136348502523928) (lf 8781587032269226901566) (lf 106507)) (node (lf 3288719403) (lf 7379535384781250838556) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8412724213885960978504) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 6125012668180596998164) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 9150503889449974857772) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 1071950177655177258) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 6493992586751244533782) (lf 3178761) (lf 3178761))) (node (node (lf 1946378261) (lf 1117009265149542484) (lf 1946378261) (lf 1946378261)) (node (lf 1144019321196232862) (lf 1008926175378800730) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357382577569822) (lf 8191102041038283653128) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522875) (lf 7305658340891777351716) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3539321) (lf 882802290967740464) (lf 1204363)) (node (lf 12416508069) (lf 1144024264971190296) (lf 12416508069) (lf 12416508069)) (node (lf 119311039013001) (lf 9150666026733141884986) (lf 119311039013001) (lf 119311039013001)) (node (lf 129207851638955) (lf 828747003226963980) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552868493) (lf 918820095219302428) (lf 909835983359918150) (lf 112711552868493)) (node (lf 16040452267) (lf 8265060165114212745244) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 9150539935839179931724) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 972868788909555732) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981046450943836164) (lf 1144016569262653498) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 954863188640956470) (lf 12416639157) (lf 12416639157)) (node (lf 14967054535) (lf 5534689829625983565832) (lf 14967054535) (lf 14967054535)) (node (lf 3326223) (lf 855785094336987158) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1080992562758418538) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1117024661063794800) (lf 14161633475) (lf 14161633475)) (node (lf 17114587295) (lf 8781442887394336833544) (lf 17114587295) (lf 17114587295)) (node (lf 3162443) (lf 7674728330355460833316) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 936856486981271620) (lf 4630683653)) (node (lf 58827831877675) (lf 1144037459110920216) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 1144030862041055296) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 7453250294686092181516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 918828891312324652) (lf 1071971067906293840) (lf 1695889)) (node (lf 1080961229026328720) (lf 819754099771097132) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709085573321) (lf 9371972926716181774420) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307144808) (lf 118759605043220) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 100615985488019) (lf 136348770959424) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550758555) (lf 112162266251328) (lf 12550758555) (lf 12550758555)) (node (lf 1108007568620961942) (lf 7305586267904576503816) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3326235) (lf 8781541974282720559126) (lf 3326235) (lf 3326235))) (node (node (lf 4362313745) (lf 1144000075715018776) (lf 4362313745) (lf 4362313745)) (node (lf 125907571876035) (lf 8043681236124437119030) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181459523) (lf 8781505937789120135176) (lf 7181459523) (lf 7181459523)) (node (lf 3391835) (lf 855785095410728998) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 9328656408) (lf 130856380727406) (lf 319495)) (node (lf 1417261) (lf 98966516006940) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 8412634141893413404744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454063665) (lf 7674737324360576057356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 139273) (lf 119858848129114) (lf 139273) (lf 139273)) (node (lf 12148170901) (lf 9150422824656682041388) (lf 12148170901) (lf 12148170901)) (node (lf 8855446076609906933904) (lf 9150666047623862812768) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140204243271902) (lf 891794097059708948) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590831888008332066826) (lf 1117002666804314119) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 1117002670831239240) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224275530) (lf 6125057697579801018376) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 936849887898239002) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 119858847760408) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 9150639002936354357302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909249589412) (lf 972891877848776712) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375461) (lf 891803992664358950) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 882798992432857130) (lf 286731)) (node (lf 15369412773) (lf 125351036977176) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 9150503897146556252218) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 8191020978444014092300) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 774704907143184412) (lf 1071961172301643838) (lf 1155211)) (node (lf 3154468903) (lf 954848888547180572) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 8634103157169387765832) (lf 7449731143) (lf 7449731143)) (node (lf 13651122103079349665842) (lf 7231817312605183361044) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161191059) (lf 102263641604154) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 9371900847131911159852) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531287650685190164) (lf 107759992111172) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3293449) (lf 972867689532129302) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 1080983766665396314) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 1026943872423198816) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 828755799051681800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 972870989006585892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3391869) (lf 8781541988576371720240) (lf 1597587)) (node (lf 12416508041) (lf 1080976068271767576) (lf 12416508041) (lf 12416508041)) (node (lf 972891882211819656) (lf 981894675969933376) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 129207784521898) (lf 7453178237092054122508) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7527046280383705464964) (lf 1026906486276390940) (lf 936857581124190278) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9150566931048665137180) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 8855464088253328293964) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800631) (lf 7453250299084138692628) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136348821) (lf 112159246352448) (lf 117110136348821) (lf 117110136348821)) (node (lf 136351858475188) (lf 1053942380443287606) (lf 136351858475188) (lf 136351858475188)) (node (lf 14564253847) (lf 7010429355525432049672) (lf 14564253847) (lf 14564253847)) (node (lf 3277077) (lf 118759605059606) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 1144050653854679160) (lf 10671579287) (lf 10671579287)) (node (lf 42336097181763) (lf 8264979114614571089974) (lf 42336097181763) (lf 42336097181763)) (node (lf 193520556818512) (lf 909828288926007304) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375437) (lf 891802893152731172) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074084997) (lf 123154362793995) (lf 936857586492899398) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1117021358502264856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 1080987063388209216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485263) (lf 7010555458514021908492) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302663) (lf 1080958477897957420) (lf 1302663) (lf 1302663)) (node (lf 12550840499) (lf 954862088592457772) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 9150666041026793046100) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905708208312) (lf 972881983049285652) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 819742003734659206) (lf 954873077803057159) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1532085) (lf 125356405981248) (lf 1532085) (lf 1532085)) (node (lf 16711885013) (lf 8191029983444245594120) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 1071939182069088278) (lf 3244321) (lf 3244321))) (node (node (lf 6510092313) (lf 94562295316504) (lf 6510092313) (lf 6510092313)) (node (lf 117111747322053) (lf 9150485880549023481910) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442819) (lf 972885280778911752) (lf 15772442819) (lf 15772442819)) (node (lf 3162463) (lf 101166210678822) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1368199) (lf 112159514787864) (lf 7674728344649111994430) (lf 1368199)) (node (lf 26941055082509) (lf 981883685282988060) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9371864833728054919240) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792259289136) (lf 118756651892748) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 663569) (lf 125356406300772) (lf 663569) (lf 663569)) (node (lf 101716973625493) (lf 1008900880973955116) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933443) (lf 9150666049822886068324) (lf 5704933443) (lf 5704933443)) (node (lf 1148553160883421374) (lf 972891878654083092) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 102814874558611) (lf 1144024265575612488) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608588390430) (lf 1026932877306921036) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066955) (lf 7305649318299359805448) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 972881983451938842) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 131953475846168) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 900822184887844922) (lf 1630279) (lf 1630279)) (node (lf 7449944135) (lf 1071975467697684488) (lf 7449944135) (lf 7449944135)) (node (lf 3506533) (lf 8781587019075087368230) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 8781541985277836836906) (lf 1106053)) (node (lf 1368103) (lf 139646432968728) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 9371900854828492554298) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076604459) (lf 6051207673089068548108) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 98966516621340) (lf 8781541999571487998020) (lf 1155085)) (node (lf 7449468967) (lf 1080949679992602652) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 8855491107652069310536) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 693635713455046676) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 918836587893719098) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 8855464070661142249516) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 6051162634893771505672) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 7010528442413815775254) (lf 3244301) (lf 3244301))) (node (node (lf 86321998758028) (lf 1117015862219309152) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 1144037462735044704) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 972870987127537672) (lf 140202833862863) (lf 140202833862863)) (node (lf 3547567) (lf 7231916400593078714404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3506557) (lf 891817192172601406) (lf 872488965)) (node (lf 12416589961) (lf 1117009263874179096) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 1080973869248479296) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574827) (lf 7010501415318493364236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385055) (lf 1144000076588236828) (lf 1071975471858434118) (lf 385055)) (node (lf 11215908654132681342992) (lf 9150593952646429409308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 9150666036628746534988) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 7231916391796985692180) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087519248530) (lf 119856096297024) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 32439015923739) (lf 102266661503034) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577716423) (lf 972858892499451912) (lf 16577716423) (lf 16577716423)) (node (lf 3277079) (lf 7674701301061115166742) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 819740897712504856) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 954863182198341686) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313232) (lf 101164197412872) (lf 15101313232) (lf 15101313232)) (node (lf 3244369) (lf 118758262505508) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 94567328481304) (lf 118760813297738) (lf 13221601413)) (node (lf 129204361715875) (lf 810742501396021276) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 1144039658134208576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317913600174) (lf 855785093665898508) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695903) (lf 12080701504) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 1116991675178090540) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353737) (lf 9150612001129799385178) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438225983) (lf 7453367392674450538516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677893641) (lf 981894678989979720) (lf 1677893641) (lf 1677893641)) (node (lf 1482909) (lf 139650057355328) (lf 1482909) (lf 1482909)) (node (lf 123709622493385) (lf 6272586614173472079880) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162407) (lf 7010510430214329516058) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207314849808) (lf 1116987273641295896) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 117111478853765) (lf 8265096208204882935862) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 7453376393276635529224) (lf 57731139018789) (lf 57731139018789)) (node (lf 3318163) (lf 972881984257245222) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 123154362794008) (lf 7674737351848366751806) (lf 79791760533807327459983364)) (node (lf 11611234469) (lf 1080962877085319196) (lf 11611234469) (lf 11611234469)) (node (lf 114362968260748) (lf 8634031099575349706824) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507124760752) (lf 828744804740546580) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14026940557) (lf 136351522422791) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680295) (lf 7822320301741961707564) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698586323) (lf 9372063010803357253738) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 1071975468502990868) (lf 3260675) (lf 3260675))) (node (node (lf 120409073901723) (lf 1117004867103031372) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866551) (lf 1144026467618766924) (lf 140200551866551) (lf 140200551866551)) (node (lf 122060489179290) (lf 6494001586253917896712) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309873) (lf 7453376403172240179226) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 100059853537304) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1053944574500143162) (lf 13893181639) (lf 13893181639)) (node (lf 7986864199) (lf 5682263784414951669772) (lf 7986864199) (lf 7986864199)) (node (lf 3391851) (lf 828759099868315690) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1071950177185366058) (lf 1597573)) (node (lf 12282290339) (lf 1008916274136809496) (lf 12282290339) (lf 12282290339)) (node (lf 119310502125705) (lf 8855464078357723643962) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630361895557480490) (lf 7305586270103599759372) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 85770967187484) (lf 936856481612562500) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 8265042150715703230492) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 9372026963314640552008) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 7674584206371291693076) (lf 991349) (lf 991349))) (node (node (lf 15944596496403) (lf 1026922978950807610) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 9372062976718496792620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112082825364) (lf 828739306377019400) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211535) (lf 765694407004733462) (lf 3211535) (lf 3211535))) (node (node (lf 516127) (lf 1117018060974129252) (lf 516127) (lf 516127)) (node (lf 15235326147) (lf 1144039661758300260) (lf 15235326147) (lf 15235326147)) (node (lf 14967070879) (lf 7231916385199915925512) (lf 14967070879) (lf 14967070879)) (node (lf 3227975) (lf 936849888569327652) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 999903583229689918) (lf 1409392645)) (node (lf 101166211170440) (lf 1026943867054456856) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813212455107) (lf 1117004865827602496) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584210991) (lf 7305658327697637818380) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187979) (lf 837764098019508268) (lf 936859780147445834) (lf 1187979)) (node (lf 16174686383) (lf 9371972895929856196636) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298487312) (lf 9371954912317672259668) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 792714905257377812) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 128652189450304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325107) (lf 1053944579466543162) (lf 12819325107) (lf 12819325107)) (node (lf 1108007568621060294) (lf 6124994647185017716744) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3195163) (lf 7674737329858134196246) (lf 3195163) (lf 3195163))) (node (node (lf 4362330141) (lf 1026906483658555416) (lf 4362330141) (lf 4362330141)) (node (lf 55530505150469) (lf 1116992771199598646) (lf 55530505150469) (lf 55530505150469)) (node (lf 827491) (lf 7674701293364533772296) (lf 827491) (lf 827491)) (node (lf 3424597) (lf 7305676356389798494246) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 100064886702104) (lf 114361558171728) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 9150359765465805717532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 1144050653250650176) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7305766414088694906892) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 109963243511880) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 9150404810258172526636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609906966728) (lf 8634103170363527299168) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1720444884026638398) (lf 7453376399873705295892) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 50031738724379) (lf 1026930675532202056) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 1008916279774150728) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117015867454554312) (lf 7453178234893030866952) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309863) (lf 972870988335497242) (lf 3309863) (lf 3309863))) (node (node (lf 3422871587) (lf 12080119832) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 9371954895824997842998) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604255219358924836) (lf 891787499989942280) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3440993) (lf 7453376409769309945894) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490004101) (lf 128651921014808) (lf 8781560010671462629438) (lf 13490004101)) (node (lf 11879686285) (lf 819740898383806492) (lf 11879686285) (lf 11879686285)) (node (lf 5436465227) (lf 8412697192288196706376) (lf 5436465227) (lf 5436465227)) (node (lf 958563) (lf 7674521155976508391444) (lf 958563) (lf 958563))) (node (node (lf 936845489248239752) (lf 837769595577647158) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503578646) (lf 9150485875051465343020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 74774643277832) (lf 1728707) (lf 1728707)) (node (lf 3482023) (lf 7010456384819777716246) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539944263818) (lf 1053958870366240852) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551833759) (lf 1053958873117704276) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034767) (lf 7305658325498614562824) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391803) (lf 936833391868379162) (lf 3391803) (lf 3391803))) (node (node (lf 10773348923200854310916) (lf 1144014369366392856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 8043681238323460374586) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161893) (lf 6493920523659648335884) (lf 7584161893) (lf 7584161893)) (node (lf 3285391) (lf 8781442906086034505770) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 8781505956480817807402) (lf 286725)) (node (lf 12148121765) (lf 1144016568389681176) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 9150485882748046737466) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 7453151215494289850380) (lf 8121032777) (lf 8121032777))) (node (node (lf 221195) (lf 136348770959384) (lf 999917877283504190) (lf 221195)) (node (lf 3288719399) (lf 9150422815860589019164) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 8855446071655795523656) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 6272586620770541846548) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1026920779927552054) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 8412670155297269645356) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531287650685304900) (lf 114361558278224) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3211529) (lf 7010501420816051503126) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 1026940571136852058) (lf 1946378253) (lf 1946378253)) (node (lf 1144019320927797406) (lf 1053962171652587610) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321435) (lf 747672311913824264) (lf 15101321435) (lf 15101321435)) (node (lf 3244351) (lf 828755800930730020) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7674737344151785357360) (lf 1335435)) (node (lf 11208532105) (lf 954875276826345496) (lf 11208532105) (lf 11208532105)) (node (lf 7969930299079227113608) (lf 9372062984415078187066) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130857656139978) (lf 7010456379322219577356) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112710479093893) (lf 981870490002604060) (lf 8781560015069509140550) (lf 112710479093893)) (node (lf 12819226791) (lf 8855355975473992138780) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 9150566957436944203852) (lf 53331750412361) (lf 53331750412361)) (node (lf 991351) (lf 747678908983590932) (lf 991351) (lf 991351))) (node (node (lf 117108525670547) (lf 109955995140103) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297269) (lf 981884786405228598) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577716441) (lf 5682263782215928414216) (lf 16577716441) (lf 16577716441)) (node (lf 3178773) (lf 891813891356016662) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 1117021359777448042) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1144050656874578040) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161129118) (lf 855785093397463048) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195211) (lf 882795693897973796) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 9059893259) (lf 118760410644548) (lf 4630814725)) (node (lf 58827831894059) (lf 1080989262411497496) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314784459) (lf 1117012562409111616) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090799) (lf 972870987395973132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302667) (lf 981879286095626284) (lf 122060287049822) (lf 1302667)) (node (lf 3959873587) (lf 98967589748780) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 8855491114249139077204) (lf 132505178595529) (lf 132505178595529)) (node (lf 136905775325369) (lf 101165002719252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10671546515) (lf 139647037456448) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 116560312827968) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568218308758) (lf 7453160220494521352200) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3490077) (lf 936831192845123606) (lf 3490077) (lf 3490077))) (node (node (lf 6510092317) (lf 98967589584920) (lf 6510092317) (lf 6510092317)) (node (lf 117111747289283) (lf 8265042165009354391606) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 7305793433487435923464) (lf 15772459235) (lf 15772459235)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 109960223064088) (lf 122058139566174) (lf 581639)) (node (lf 26941055131685) (lf 900818891990171676) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920055308) (lf 8633995070778330677320) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792662138960) (lf 891789699013197836) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3288473609) (lf 119858848161882) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 9371783753541599313964) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609772716176) (lf 9372063005305799114848) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140204243271870) (lf 7674755343157132083220) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590957989897410068490) (lf 1117002667811340360) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 1144024268595511368) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558297154224275482) (lf 6272631650169745866760) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 118759605092378) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 123157382692888) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 9150666024534118629430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909249589412) (lf 8191291192222633558024) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391845) (lf 8781541983078813581350) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 7453376411968333201450) (lf 548875)) (node (lf 15369281669) (lf 128649974513688) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 8412670162993851039802) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 666609717644263436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269899) (lf 98966515712007) (lf 7453376426261984362564) (lf 1269899)) (node (lf 4228243499) (lf 1008892084880932892) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 8855464086054305038408) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 102263910039610) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 9150566939844758159404) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530437) (lf 5460866824533992112136) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 7010510428015306260502) (lf 3326217) (lf 3326217))) (node (node (lf 10537361557) (lf 1117012563684425818) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 1053965470187470944) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 7010528434717234380808) (lf 15101321423) (lf 15101321423)) (node (lf 3375425) (lf 765702103586127908) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3416479) (lf 936845486496284720) (lf 1597603)) (node (lf 12416589989) (lf 1117004865827602456) (lf 12416589989) (lf 12416589989)) (node (lf 972891882211803272) (lf 1008916274136809536) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1071985919098699946) (lf 972862191302819852) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980976582794) (lf 1053928084040663068) (lf 8781587036667273412678) (lf 7527046286980976582794)) (node (lf 62126769446959) (lf 8412724189696705167388) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 9150611993433217990732) (lf 62128917192781) (lf 62128917192781)) (node (lf 974903) (lf 972870987932844052) (lf 974903) (lf 974903))) (node (node (lf 117110136283269) (lf 112159514787904) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 1080963978207559734) (lf 1531963) (lf 1531963)) (node (lf 16577667223) (lf 7305577260705321746440) (lf 16577667223) (lf 16577667223)) (node (lf 3162391) (lf 999900282413105174) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1144050654123114616) (lf 12819095707) (lf 12819095707)) (node (lf 46734412128323) (lf 8412553067204515938358) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179345) (lf 936849886690279432) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457357) (lf 972891879727824932) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 85770966892568) (lf 118760544862278) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 1117024657037197336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 1117015860944044096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485231) (lf 972874285930905612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433735) (lf 1116987274648551468) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 1008905284121002028) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 9372026969911710318676) (lf 132506252353741) (lf 132506252353741)) (node (lf 16711876792) (lf 8191210134026410508308) (lf 16711876792) (lf 16711876792))) (node (node (lf 1677910037) (lf 954873081225707592) (lf 1677910037) (lf 1677910037)) (node (lf 1532077) (lf 128654940913728) (lf 1532077) (lf 1532077)) (node (lf 15101272265) (lf 675614717875765256) (lf 15101272265) (lf 15101272265)) (node (lf 3277089) (lf 7231862351899992031258) (lf 3277089) (lf 3277089))) (node (node (lf 6510092305) (lf 1008900880973791256) (lf 6510092305) (lf 6510092305)) (node (lf 125907840344261) (lf 9371846809433940754486) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 8191237149027105013768) (lf 15772442787) (lf 15772442787)) (node (lf 3211615) (lf 7231979452087373643814) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1630343) (lf 116557292929048) (lf 972885284402790462) (lf 1630343)) (node (lf 1351106279510458380) (lf 1008905283047260188) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 8043735289215570313288) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 5682272796012252938260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 128654941151338) (lf 5436219409) (lf 5436219409)) (node (lf 12148056213) (lf 1116987273641459756) (lf 12148056213) (lf 12148056213)) (node (lf 5704933395) (lf 9372026978707803340900) (lf 5704933395) (lf 5704933395)) (node (lf 3195139) (lf 936830093333495828) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 1144024265844047944) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 1053954475071193164) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245001371) (lf 972867688592605192) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 7305793443383040573466) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 136351522422808) (lf 12013887651) (lf 12013887651)) (node (lf 5302198343) (lf 954865381221597242) (lf 5302198343) (lf 5302198343)) (node (lf 7449944103) (lf 999873891047030792) (lf 7449944103) (lf 7449944103)) (node (lf 3424615) (lf 118758396723238) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 7674755355251759988778) (lf 1138821)) (node (lf 30239724199971) (lf 918844280247222296) (lf 30239724199971) (lf 30239724199971)) (node (lf 110514274869385) (lf 9150566947541339553850) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630363545429098570) (lf 6272568601973985820684) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 42333143932933) (lf 819740903416971292) (lf 7674755369545411149892) (lf 42333143932933)) (node (lf 7449600047) (lf 1116978477548437532) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 9150639012831959007304) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 6272631656766815633428) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 981886982677020730) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 9150611975841031946284) (lf 135802505322647) (lf 135802505322647)) (node (lf 118761551708356) (lf 6124949611188743929864) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260685) (lf 7231889371298733047830) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 1144037459715145824) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 1053967669210726500) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862815) (lf 8191120055436793167880) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178821) (lf 972874287541518372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 909831590682116158) (lf 1409359877)) (node (lf 828759099600830600) (lf 1144030862041055256) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 1117002666804314176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929871) (lf 972867688861040652) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 98967590330412) (lf 999907975907491910) (lf 647199)) (node (lf 11216124826914795126800) (lf 9371954881531346681884) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192721) (lf 9372062994310682837068) (lf 62128917192721) (lf 62128917192721)) (node (lf 2089207) (lf 7305703368091958116372) (lf 2089207) (lf 2089207))) (node (node (lf 954862087049461892) (lf 123154362794048) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 900822192135667770) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14966907031) (lf 8191020976244990836744) (lf 14966907031) (lf 14966907031)) (node (lf 3293463) (lf 855766399552307222) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 900805692213133336) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1008906378532094006) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709958062288) (lf 7231979435594699227144) (lf 123709958062288) (lf 123709958062288)) (node (lf 3342673) (lf 828755801064947750) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 12080701464) (lf 111063023288394) (lf 11074183301)) (node (lf 129205167055019) (lf 774704902110019612) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 1117021358502264896) (lf 1679437) (lf 1679437)) (node (lf 9372026984762365821102) (lf 891813890684928012) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695919) (lf 12080734272) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 6863008545114027376684) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 9150639022727563657306) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563640414) (lf 7674728321559367811092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 1417373) (lf 918844287226576968) (lf 1417373) (lf 1417373)) (node (lf 136904298930389) (lf 7010456377123196321800) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211559) (lf 7305658335394219212826) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 1144008871808172056) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 8855392018564662329398) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604255219359170628) (lf 7674737322161552801800) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342687) (lf 855775195645329446) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205138888510980100) (lf 123154631229464) (lf 972886383914434622) (lf 9740205138888510980100)) (node (lf 11611234445) (lf 1116991674104348700) (lf 11611234445) (lf 11611234445)) (node (lf 112713499443340) (lf 8855392028460266979400) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507124760752) (lf 7010438369321756573716) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456905) (lf 136351522545784) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 8043681230626878980140) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 9372063014101892137072) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 999880488116797460) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 1008922873824018516) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 981901279079645268) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410617757850) (lf 828753600028393480) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408183) (lf 7674737332057157451802) (lf 3408183) (lf 3408183))) (node (node (lf 55528357404707) (lf 954863182198259736) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893165251) (lf 1116994970222854202) (lf 13893165251) (lf 13893165251)) (node (lf 7449665575) (lf 6051198665889813790732) (lf 7449665575) (lf 7449665575)) (node (lf 3441003) (lf 7010555475006696325162) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 936849889374634032) (lf 1204359)) (node (lf 12282355879) (lf 1026930672914726936) (lf 12282355879) (lf 12282355879)) (node (lf 119311039013061) (lf 9150611983537613340730) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411962059) (lf 675616916899020812) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017446539126980612) (lf 85771235622940) (lf 118760409989188) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 8412616103305648078876) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 9372062992111659581512) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 972867689397911572) (lf 958565) (lf 958565))) (node (node (lf 46731190509587) (lf 1053944576715079738) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 837769598329110582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967054547) (lf 7305541231908302716936) (lf 14967054547) (lf 14967054547)) (node (lf 3244303) (lf 7231916392896497319958) (lf 3244303) (lf 3244303))) (node (node (lf 778271) (lf 1117018061242564708) (lf 778271) (lf 778271)) (node (lf 13624729795) (lf 1080992565509881962) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 7305703361494888349704) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260743) (lf 7231979450987862016036) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 104465953521726) (lf 2483134469)) (node (lf 101166882275464) (lf 1053965465221333016) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416455883) (lf 1026937269984591936) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735147) (lf 828755799320117260) (lf 8523735147) (lf 8523735147))) (node (node (lf 1187975) (lf 94567328645164) (lf 118760812642378) (lf 1187975)) (node (lf 16174686381) (lf 9150638988642703196188) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298454544) (lf 8634103163766457532500) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1693419988264583272) (lf 855785094202769428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256524826167014998022) (lf 131950455947328) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325099) (lf 1116994974249844794) (lf 12819325099) (lf 12819325099)) (node (lf 999917878626533526) (lf 6272568599774962565128) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3244315) (lf 972886381230080022) (lf 3244315) (lf 3244315))) (node (node (lf 4362330137) (lf 1053928081825431576) (lf 4362330137) (lf 4362330137)) (node (lf 97926681079912863791333380) (lf 1144014369366474806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 972881982243979272) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 7453250308979743342630) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 102263641554968) (lf 1071971072872398928) (lf 1105927)) (node (lf 8633913991695816810634) (lf 9371720694350722990108) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 7822338331533634011208) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 7305793435686459179020) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 139277) (lf 112162266767436) (lf 139277) (lf 139277)) (node (lf 12416622771) (lf 9371765739143089799212) (lf 12416622771) (lf 12416622771)) (node (lf 8265082710607389065360) (lf 9150612004428334268512) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140204310388959) (lf 7674737328758622568468) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 50031738740763) (lf 1053952273028038728) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 1026930678283665480) (lf 35738356244511) (lf 35738356244511)) (node (lf 1794139) (lf 7674539163777948139528) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 972874286870429722) (lf 3162411) (lf 3162411))) (node (node (lf 6644097059) (lf 109963242962968) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 8855464076158700388406) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 8781541966586139164680) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473761) (lf 7674737338654227218470) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13490069641) (lf 128652189450264) (lf 972891881472655422) (lf 13490069641)) (node (lf 11611185293) (lf 9150404801462079504412) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 8634058121173113978952) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 972859992816402452) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 100064618348598) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 7822338316140471222316) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 666609718516678668) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 7305604289999667413014) (lf 3514795) (lf 3514795))) (node (node (lf 8043618171440365453450) (lf 1080980467862077524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 860289795624386718) (lf 1080980470881976404) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825498701915) (lf 7453232278088559411208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 118757591416858) (lf 3440955) (lf 3440955))) (node (node (lf 12148056227) (lf 102258876825624) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 8265042167208377647162) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032805) (lf 828743704692031500) (lf 8121032805) (lf 8121032805)) (node (lf 3309935) (lf 891813892698193962) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 7305793452179133595690) (lf 548869)) (node (lf 15369347237) (lf 109955995140120) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 9371846811632964010042) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642341) (lf 7674512144379207122956) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 352267) (lf 139647037456408) (lf 118760007335998) (lf 352267)) (node (lf 4228259887) (lf 9371783744745506291740) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 9150593976835685220424) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 828747003763834900) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1116992772475125814) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 8855392013067104190508) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531287650685304852) (lf 936853183950094398) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227913) (lf 7231862349700968775702) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 1053962168901124186) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371806279240076607646) (lf 1117012566435889242) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025195727) (lf 8781397851398063046664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277119) (lf 7010528450110397169700) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3219847) (lf 972886382974910512) (lf 1597579)) (node (lf 12416589991) (lf 1008918473160097816) (lf 12416589991) (lf 12416589991)) (node (lf 936859236700815496) (lf 918844280247222336) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857656139946) (lf 7231817308207136849932) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 6346382602072256233604) (lf 1008892087498440732) (lf 972891882009526342) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 9150503880653881835548) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434569) (lf 9150593979034708475980) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 6494019607249497178132) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283283) (lf 109960223064128) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 1008906384169500726) (lf 16711622839) (lf 16711622839)) (node (lf 14967054487) (lf 6124985639985762959368) (lf 14967054487) (lf 14967054487)) (node (lf 3195157) (lf 909828289865531414) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 1117024658043895920) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 7379535399074901999670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 882806691161735176) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 7674737337554715590692) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 107764488405060) (lf 9463472261)) (node (lf 58827831861283) (lf 1117018059967332376) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314800843) (lf 1026943867054456896) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735759) (lf 765688909446594572) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433739) (lf 1008900883591462956) (lf 130856380121192) (lf 1433739)) (node (lf 3959840803) (lf 900818893063913516) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353743) (lf 9150639019429028773972) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712122584) (lf 7305766418486741418004) (lf 16712122584) (lf 16712122584))) (node (node (lf 12282159251) (lf 139647305891904) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 119858847760448) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 7674521149379438624776) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 118757322981398) (lf 3178785) (lf 3178785))) (node (node (lf 4362280977) (lf 819749693805658136) (lf 4362280977) (lf 4362280977)) (node (lf 125907840311491) (lf 8412616117599299239990) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 7453367386077380771848) (lf 15369789635) (lf 15369789635)) (node (lf 3473755) (lf 936849888703545382) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 109960491499544) (lf 130854232637544) (lf 1122439)) (node (lf 26941055131661) (lf 918833290499686428) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 8855355999663247949896) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138928) (lf 909804097522712588) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5435957257) (lf 123157383012448) (lf 5435957257) (lf 5435957257)) (node (lf 12416622757) (lf 900814488306450476) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 8855491123045232099428) (lf 1728595) (lf 1728595)) (node (lf 140204243140798) (lf 972888580119150612) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 87421711769747) (lf 1117002666804314123) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 954875283268862028) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224209946) (lf 6493992579054663139336) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375405) (lf 7305766421785276301338) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 125356405981208) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 9372026953419035902006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369535652) (lf 936823496263729160) (lf 15369535652) (lf 15369535652)) (node (lf 3424613) (lf 8781559997477323096102) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 7674737340853250474026) (lf 286739)) (node (lf 125906229436549) (lf 131948912050200) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532530700077006856) (lf 8855392020763685584954) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282196226605860028488) (lf 8781316788803793485836) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1400971) (lf 98966516588572) (lf 7674737355146901635140) (lf 1400971)) (node (lf 7449468971) (lf 1026906483658850332) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 9150611991234194735176) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 7453178241490100633620) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 900822189115768890) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8412724198492798189612) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530389) (lf 5534653800828964536328) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765))) (node (node (lf 10537361549) (lf 1026943869403299936) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 1080987067951743072) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 7305676339897124077576) (lf 17114603743) (lf 17114603743)) (node (lf 3408193) (lf 828759099465662500) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 118759067811888) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 1008922871206674456) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 1026930672914726976) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 693631315408535564) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 1080949681804935196) (lf 999917877820375110) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 8634085118581622439964) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418129) (lf 9371972922318135263308) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114800375) (lf 765693307493105684) (lf 17114800375) (lf 17114800375))) (node (node (lf 810733704834072708) (lf 116557292929088) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638576115739) (lf 1116992775226589238) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967005383) (lf 7453151213295266594824) (lf 14967005383) (lf 14967005383)) (node (lf 3211543) (lf 101165136936982) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 774704900767711256) (lf 14966579355) (lf 14966579355)) (node (lf 55530505150531) (lf 9150422830154240180278) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709958062288) (lf 118759604944904) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490125) (lf 936838889426518052) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 85771235328024) (lf 108864000032838) (lf 10000375941)) (node (lf 129205167038635) (lf 1144046255204073496) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 1144037459110920256) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144046262788374734) (lf 792710507210866700) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1695879) (lf 1116987274916986924) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 1026919682630516780) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 9372062998708729348180) (lf 123709085556881) (lf 123709085556881)) (node (lf 3113076) (lf 855765300040679444) (lf 3113076) (lf 3113076))) (node (node (lf 13745439023113) (lf 954873077803057163) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532061) (lf 131953475846208) (lf 1532061) (lf 1532061)) (node (lf 16711950553) (lf 6051225685288554807304) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 7305649328194964455450) (lf 3195173) (lf 3195173))) (node (node (lf 10625612833327407104016) (lf 1026915279751708696) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 112713432342661) (lf 8412634131997808754742) (lf 112713432342661) (lf 112713432342661)) (node (lf 1053967672365564066) (lf 882780300735184904) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3244383) (lf 7305766428382346068006) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122313) (lf 119855827861528) (lf 882809987549134910) (lf 1122313)) (node (lf 97318390292645) (lf 1026919681556774940) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968260804) (lf 8265096218100487585864) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175186128) (lf 6124994653782087483412) (lf 16175186128) (lf 16175186128))) (node (node (lf 9731940489) (lf 128654941184106) (lf 9731940489) (lf 9731940489)) (node (lf 828761849185206420) (lf 1144008871808335916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107586627) (lf 9372063007504822370404) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 8781587009179482718228) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 1026932874555457612) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309487) (lf 1080976072835465292) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489244874) (lf 738665112659066888) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244337) (lf 7674728324857902694426) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 139650057355288) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 1008908577555349562) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7986815047) (lf 1071931485487693832) (lf 7986815047) (lf 7986815047)) (node (lf 3211625) (lf 999890383721447462) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 909820590197129258) (lf 1204357)) (node (lf 3691372583) (lf 954873077803057176) (lf 3691372583) (lf 3691372583)) (node (lf 119311039013063) (lf 8412724206189379584058) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545429098538) (lf 6493929530858903093260) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 42334217805837) (lf 837755296490422279) (lf 909834883848290372) (lf 42334217805837)) (node (lf 11879702699) (lf 1144000075715313692) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 9371999941716876279880) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 6493992585651732906004) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1008908580172857402) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9150638997438796218412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118761551708308) (lf 6272523563778688778248) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293453) (lf 7305676347593705472022) (lf 3293453) (lf 3293453))) (node (node (lf 253979) (lf 1080989263955099748) (lf 253979) (lf 253979)) (node (lf 13624713411) (lf 1080989266974998628) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 765686710423339016) (lf 14967070927) (lf 14967070927)) (node (lf 3342661) (lf 792723701350400036) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 936853188446388286) (lf 2483101701)) (node (lf 101166882275492) (lf 1026940568519524376) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291179273090748661770) (lf 1144024264971190336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523751535) (lf 738667311682322444) (lf 8523751535) (lf 8523751535))) (node (node (lf 647215) (lf 98967590363180) (lf 8781650087062056714310) (lf 647215)) (node (lf 11216124835161333678096) (lf 8855464061865049227292) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553310987325458780586000) (lf 8412724220483030745172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783927) (lf 7674638249566820237332) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957683957892) (lf 125353386082368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 954865387664212026) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577716375) (lf 666607518621007880) (lf 16577716375) (lf 16577716375)) (node (lf 3326231) (lf 7305793441184017317910) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459926) (lf 954848888546885656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042054213) (lf 1026920777310011446) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101264080) (lf 7305766411889671651336) (lf 15101264080) (lf 15101264080)) (node (lf 3375445) (lf 7010528451209908797478) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 12080734232) (lf 118761215950928) (lf 13221666949)) (node (lf 129205167022243) (lf 7379472334386467536924) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 1144042956669141056) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788145326) (lf 936849886958714892) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7600842271574581133446) (lf 109963242962951) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 819749694476828716) (lf 12550824099) (lf 12550824099)) (node (lf 132505178546321) (lf 9150666044325327929434) (lf 132505178546321) (lf 132505178546321)) (node (lf 1720444884563640382) (lf 972885281584218132) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 32437673631771) (lf 1008916277022687304) (lf 32437673631771) (lf 32437673631771)) (node (lf 102266662387868) (lf 954873084245606472) (lf 102266662387868) (lf 102266662387868)) (node (lf 136903762026697) (lf 7231817306008113594376) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227943) (lf 972868789312208922) (lf 3227943) (lf 3227943))) (node (node (lf 2885984291) (lf 100067638165528) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604255219359170596) (lf 972886380290555912) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3375457) (lf 7305793449980110340134) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205143287027277830) (lf 125353386082328) (lf 891817186803892286) (lf 9740205143287027277830)) (node (lf 11879686309) (lf 1144013271868620828) (lf 11879686309) (lf 11879686309)) (node (lf 114362968211596) (lf 9150539933640156676168) (lf 114362968211596) (lf 114362968211596)) (node (lf 16174940336) (lf 7305586274501646270484) (lf 16174940336) (lf 16174940336))) (node (node (lf 14026940553) (lf 136351522578552) (lf 14026940553) (lf 14026940553)) (node (lf 65425170161703) (lf 8412616112101741101100) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916691) (lf 747672312786239496) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 1071938082557460500) (lf 3416479) (lf 3416479))) (node (node (lf 6862900449933387776138) (lf 1026937272333533268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866527) (lf 1008922876843917396) (lf 140200551866527) (lf 140200551866527)) (node (lf 999919527894007962) (lf 7010510420318724866056) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522871) (lf 972886381498515482) (lf 3522871) (lf 3522871))) (node (node (lf 55528357404677) (lf 1026920777309929496) (lf 55528357404677) (lf 55528357404677)) (node (lf 927851487757353094) (lf 7527172404258653405242) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7986536487) (lf 6124985642184786214924) (lf 7986536487) (lf 7986536487)) (node (lf 3457387) (lf 972874287944171562) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 7305793455477668479024) (lf 1335431)) (node (lf 819750800901554310) (lf 1080973869248479256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 9371972912422530613306) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962027) (lf 6125012663782550487052) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112709673787525) (lf 900805696441352220) (lf 999906876395864132) (lf 112709673787525)) (node (lf 11745452199) (lf 8855337961075482624028) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 8412670172889455689804) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 7305658332095684329492) (lf 958549) (lf 958549))) (node (node (lf 46731190542357) (lf 1080966174479351866) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 100067638247478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352199) (lf 972854494452875272) (lf 14564352199) (lf 14564352199)) (node (lf 3260687) (lf 7305703369191469744150) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1144039658738401380) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1117021362528911466) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 972874285662470152) (lf 140202699612319) (lf 140202699612319)) (node (lf 3342663) (lf 7305766427282834440228) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 1071961177267748926) (lf 4630618117)) (node (lf 101166882259080) (lf 1080987063388209176) (lf 101166882259080) (lf 101166882259080)) (node (lf 129206509478091) (lf 1080980466318344256) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361578709332567638062) (lf 7010528436916257636364) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302673) (lf 900814492534374444) (lf 118761215295568) (lf 1302673)) (node (lf 132503030833297) (lf 9150666010240467468316) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 8855464092651374805076) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 891813891221798932) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256632915856673923078) (lf 131950724382784) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325083) (lf 1144016572014116922) (lf 12819325083) (lf 12819325083)) (node (lf 1108007568621060246) (lf 828744803935240200) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083))) (node (node (lf 4362313753) (lf 1080949679992307736) (lf 4362313753) (lf 4362313753)) (node (lf 112713432342723) (lf 7527172402059630149686) (lf 112713432342723) (lf 112713432342723)) (node (lf 876643) (lf 8191210127429340741640) (lf 876643) (lf 876643)) (node (lf 3490133) (lf 8781415882289246978086) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 102263909990424) (lf 122060287705182) (lf 73735)) (node (lf 8633913990596238000266) (lf 819754098697355292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 8043699260418551283784) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913457) (lf 7674728317161321299980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 116560313245780) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 837764092986343468) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855378520966094717072) (lf 9371972933313251541088) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310388927) (lf 972886381095862292) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738707987) (lf 1080973870792310856) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956091) (lf 1053952276047937608) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909840411) (lf 972862191034384392) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 855785094605422618) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 112162266251288) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 9150611981338590085174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369781444) (lf 7674755336560062316552) (lf 15369781444) (lf 15369781444)) (node (lf 3490145) (lf 972886382303821862) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900799099506311300) (lf 131950455947288) (lf 8191291221909447508030) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 9371765730346996776988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 8855419050058031251528) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 8191029990041315360788) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 100064886784054) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 8043699245025388494892) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 118757591523354) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 972862191973908502) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539877081226) (lf 1080980468130512980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019321196298414) (lf 1117009267901005908) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 12913153249393756454942) (lf 7674593206973476683784) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 1071975468905644058) (lf 3473723) (lf 3473723))) (node (node (lf 15369281699) (lf 1026922976333217816) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 8412616119798322495546) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 7010429357724455305228) (lf 7047258185) (lf 7047258185)) (node (lf 3342703) (lf 909828291207708714) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p33759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c06f826b007a026290dc0ff029a04ea8e2c02b07cd43de8e2824ca1d3023c874480d809a43da05cc0b90cc2203290cc56121d5485e03392168e3f1c7c05c52178a9a01fa90ac0f90922035a909c0f92423124c06b4a8194f20d8c540520f8576035a395c7fb0e5548362698676a4170e4c8c447a5800a01c23cdc28b22d51c6607c87188e3b209c3d24719811e0a5c06b444f8122113a15fc2bf01ad001e05c87190e3a209440a87030f36001c1f744538122114a904c06b0532035a903c4cd0ced480e0d080852405001e0038074a40b0bd48bf520382060bd439852018f6212e2391c723017147fe05c8719104a1c0c03a51fd80be054409e51fb866643aa8b2c2f10e61073e0a881ce905b1c6405c480da2ca0ada3adc82d101a1a2a38bc0990e2e1d6a8fcc05505d604ba8fac05f23e947de383876e80ef017c03b51f5806e01c28f9c15101c60a148bf51f180be00e42058072a3df0e2415b44bd8b5212f28bfc05f233e1f4c3ad8219001e00148bf519f80be1c2c39a919ea3db017c0a8813e8f0f1fec3c351eba32e1cf28c2c0110172461437651e98fa61d928f3c1b10631479614e8658a3c70354271479f8f161e7a8f0c7890fa61d0238dc71b0171477e14e866ea3bb017c06d809900e6476e3838712a3b3040c09d4249866209228ebc1ad23ab0a6c1c151d3810e092240dc69b103547461af838aa39f20ec3bdc82d0ef5073e02f80e30332073c09d91970e9546be3fd8762a22b1d9438bc7d30e2d09e604580f104f246ba35fc6bf10571b3c40c882d10551b0634d84e90d811bf637e87be90371a8c35f47c3905a1f0a3dcc81d10351c8639080b88f1b20b43dc475d8eba4454159477987161e343bc50e58bfa43928e6c2c506ce0cda41bc839106e43ca393c727104e1c128e5c49501ad472625085a4a34f03bc8d35161817e03148b051c780d206c4182814aa38b02e48c2875ea38720943ae51c18b5a15023abc8150ead46fe3a58707902a1c1a8dbc063236d46f60a881ce8e63018439851bb90721de2398c0b90e3a1bc63788731028146e63af919b056946de01a80708e23209c3885167a2ce0ad2875c68b0d9e43ac40551b5a2821b628a5c69b229546ce86c87e2a2ef1a2c8bb87e2a36344342eb51af80a2029a8d6c8270ebd46ae0cb81850172026c38c88250e1d46a606f826b0569469e0458047014d469638e80b8a34720543cd51a18b4a14ea8cfc071000604ea8cec7112337209c3b651998122123c06b5195a32a02e23b9c7730171465e40a8730a32b1cc440a871c8ee71c7c889813a8deb1bd43b95193904a1cb28c1c06123054646030803701c605448b1c0710172458c381518f8ff61cfa88bd117056546360cf813aa3170a9418e4753904a1d4a39dc8270e751e664128798a31302e438e86f10f360fba8c3c0b90e764616413871a82f702340bd51838206460605c871d0de21cc409e4759820a052a399c7330ff61d628bfc13b00e245f639688250e0545ee0e781210e9245e64138726a2ef20e4405516d811e45b2885c091221545d637a875aa2e716f48b8c6150e031c043f8516f90761fce41687f2a2db0a8412e516b83b208628b4c2b322cf02e48b2c76b22c7209438c5161809e029a8afc5130269201e33386fb8df6201a8aec6a30dae456e86d86bca2b31aa48abd1410dad437e251846e82ff02340bf43818d46437a1bfc38101a20dfa8aac677092a19623bbc3cb0a291bfe37f8776a2a7152c365515183d207ac34c513fa27e16aa8a7c5570d8d1b0628387bf0d821bf637e8820a29b0cdc3448564a29745048795149814211da8a3c2c10ce1451635286050d7943ce35186d88def1bdc41590f2a25344a43bc51438d661b1a8a0c8370e031c04414c8290d9d44fe89a87d8a27b0794017478d8e021e3289dc4e90ac91eee35586d88df31eec37c882f905e1b3a89cc5ab226f1ee441687d8a26b1bdc41586cea267128c33751318d361b02407c80f0d1544be40e87baa25b1abc372512b822a044c34c47c190721f02894c839102d449e34c9125805200ac2e7512383de0a8c12d51218542096288fc29f04b51f6e222846e89cb16ac40d881d0fb5136e26d80c309c9447600b802b07c109ce0f0827304b10b961728109025d44061ce9100a23704140974cab995617ec2fe8cb2995732b43008caaa233378c2008dd6a22f1d4c88ac8250ed50fde03683f68f3b1e74889c7fb0e65444606480cf005d443e34e85db221b1b3c3f3881d105d07960f181e50d3114f629e806d092e0fda885c49908a5442635886c6a20f19bc33b829d0f97128406b45818d1a1a4c29f44bb88fe12ec2c087b1104a1f2a882c1050261440e2ac86cca203024424b844a8a87150c347853ca1ff082c2f350fda1f614f287ac091072e43d287dc49100da10441ca83f6a1f3019c248841907ed43de03380f7083e01fa87ac467091e112a107c6cf071620ac416878e8407083c101802ea1e71a6c36750f1886243be2b190ed8d9e1f04875c839105143a6151825ca1cf079c12c50e58d361afc2eb90e390321f9641687e4a1c310c42b444d58986135406b50df8d7e437636b90db902e436641c8836a1af04540bc50d58d361a9c36050d389ea13dc01750d1855e19aa867c2c506b60cd2866c1e7053e087a35ec69b0d79432e25584b1194d) (ReplayFast.packedGroup 6 0x4c3e897877ca61b1714312530b888a15ba984c5c70bbd4c1e3ec85aaa60b0f442ef53038b9200ba980c7bf104244c297fc7c525fb44bc28352fb8d4644c297cc2a107054bde40c9130a5eb1ee4283868122614bce33f85d4a5e304a428d52ef8b92171c01752eda1da159a975c68322614ba6279856ea5cf05bc15fc4f90ae10ae615c82bea5cb192432380d709b216ca971c64901ad4b862c785b2a5bf151c2d752dd8a8e16c296dc2a90ca54b6625185b2a5af1ad437352d5875211ba969c24f0c4d4b462e285e0a59f166437352cda2661182965c6410cdd4b2634e8828a58f078412d52c58f721fd2961c82b22614b063dc9130a57f124c26c80d6a57b13a42b452bb8112121c3f052b980a602a21b6c33106d94ade2278453072e11da1b4c28707120da295ac03901ca102c03a52b3850e0e24390878906d14ac62cb92af89f215ba956c1ab021a05da955c6b50dc94aa634c81e5005e171c10852a7834a0bd409d52a589f216142b752a382ee05ec08a856ea37309940eb91b8a5430d3c05352298b9a48a294fc5cf0d314a762c785ae873f0e841cf8698a1ef021c146833121ed1cce17a87a50e66086294dc2f501fe1e6c399813a9f8b3f1481a5299a4060f8294bc49107ed4a0617a9280a52b13c428a52938c8e1b8a948c68d0d914a3e03481b101ad4a3635a858f0dcd4a2e0d9814aa513192c37152878b8a177a942c6410c514a0e33682c2a4730a2c0ec808700c64694390875723d248e2940c063101e49fe39a91750f3549be3ab926ea4fb16ec2ec527b81aa137293cc1b506f949de19881a102c149d614d81b524251f2e0da87caa4e715242788776a4e3190c06b522f836201a4917526f85e21e6a936c1d101361c443a45261a4060f9218ac4a124c10c3618a830d0d311f2e15487caa4d7171431551bfa37e0742930c6e124c149a62489250a4cf0bc41be5265a37620a2931c02d07c548063f092008d171e0c34552618552195a92fc029042149760c880a6a4b704f48f58162a49b49341be5239843209341789238a4b348e4126473f82c21cfc126525783ca084292ac70700e9494e24f9251872a0fda927c37f06fa1ad4926c2a90dc5492e35a86e2a49306c43ac52478552491624f80d6a487132c33b51b9850646e412552418f6212da91fc6e105520e1291ed10d0bb148ee3e08562a4730cb41be52378e0e01c291ac0f308da02aa919c07124371c0c8c987fe8ebb021c13281d70eb948568be8070a4070e6c1cc8698a31b01c48be918ca3fb0df41bf82a90ec31ad42c786e28ea307e43a88760863f061c18f51f38fbe16aa8f7c45f23bb1ebc40951aba32e05028cdc10523f146463b087570f35445e0a8918c904f1ae418c431f8202209a18bc3170d220c7a41cc103028120d603191169067068c8c1475d85061d7238bc0830e2d20c606e91aa905b06648c84827851a466a124c087049112f623f84bc904b0a1c8f7481d8522480a40ac08323b9203e0cc921a901301b490a47ff833247f23fec19923e501d602f807480e3017c038407380be01ca2ecc69d0bb1058604281608433018c10c409d81060272125c0870495058e042816282cb02140b240998106026221bc089086d0fbe03283ee828301840a0413d80c204f209fc061027d04ee030813a886b022421a409b8106026a3fdc4ad08bd142e34f850a8a131a7c28445078d3e141a126c087049910e604484388d871a6c36145058d3e14122edc69d0bb5175634e85d48baf1a742eb47f9903a203a3f6c81d0fd91f9e40e87e68ddf20543774751902a1d42394c8150e511f86412882c8f4720943fc4793904a1e8a3c8c7930f211e0e3c987828ed31e4c3b447df8fc21f7a3e4c7e10f911efe3f087be8f5f1f843d747458fc21d123fbc8090fed1eb640487ac8f4320243d047e990121fa2379c8390de51fc641c87f08f171e2c3ff47d58f161f523dac78b0f691e5e3c587968fa71f4c3fe47d18ff61f423a6c7fb0e991bb641386ec8e9f209c3a746cf906a1b3a409c8330d9d204641886ce8d17204c345480b90221a2a379c80b0d15004637980108ddf1bbc00846ed8dda0042918c33103420a341b4479b80c61e6a8c6c10300c24632915c1972455454e3589152a247023c891511f811e447a890c08f22410b9602a82e484e7023c139444b8122112a057c08b015d02ae04580aa889b024422644518122114210fc06b043d0986047826084b3023c12c425b811e096a12ec08f04b9439e04790e684bf023c12f414b80d2052a03fc06700fd02a604580a8814f022c05340ad811602b286bc08d21ad05e6046817882ef02340bb417d811a05f2866c06b219948be15491ca8ebb1d74125522d8d5a43aa3acc0690eb148ae042810103060582914c5cb005d46de07291b6a44b154488451d9830a060c702476581d20a1c3b2519b810e0684198922502c11d7e8cd875e8de302140d083310206018c14881d905ea1bc23d2c1a100c60bd48ec476587120aca396c1a101ca017c198828723b21cb4412870300be021c8cf87d30eca1e9412652278d1a18aa378c24d0de21d82912c73f0499488e2d2922189f215d28d7c6410dd11cfe8d7873ea43f467c3c4c7d30f113f167e282f51e4d1ea63c587a8a2d7132c2374739904a1ce288bd16b0486445a38bc28501be45ac1338716a43b)) (q (ReplayFast.packedGroup 6 0x51542d2545b80da01a42788540a8ab13e42a04fef80d2019ca2a854b1fde42dc9adce731a5201a403390c9829a34fa85bc01d0026352a739c15102a639ca7f7d4550aa2152c7f790b700d24d6ca2750b79fde01b40358067216e34dc69385f11a5942de036806b00d2019c0a68d3b1a8617c46a64ff19a8e05346984fef803a004c17481349a9704c41a981349a6b01a40338d4b029a34d27f0d0b71fde3f842f58ff0a16f432485a85ed216d43262f885f5219147ce8f986d8a8ab5154a0151f3a3e62102a2cc3630f76515e1c58791108551561948854a8a734b4a28c5f11a6d39be036806b00d205440a98e6f1cee17c4740544f92aa21940e58926a6b705440a98e81080a4d6aa26c19328970d3c0bf4e7b82a2054c73d5449880a3d12447c88f10a9511e35786c8a88b01b403480671e4a05446d4544380d601a4164831ca8835064983436983360da292ac6930d2e07c23d9c261069a096a3d3c0db090a157c1c8845b086a49543d344b7896e49543d9543f808e03bc03f543da2220fdaa1dc49f07ed50e63708658a86f11ac88ac39708951d0635b86e484930cc4133824902c2000c007911484931d048c791e90e2a09240028098a86b157c0b251158506445241cc19f107150ce27d83a50d3150c60d28140a85f10f4958525b833e040c0c1814d24b550b60c68138a5b74b6c3b0542b893618741d2844ca84b151c9dd4781a84a1e023e3c7f70f8d50a60aa833691bf279c537811f16f1223e447811f11bd509e40c87e50ba950963e48564a8471abc363542189e2507e35c86988d970c9c36547778aae1ddaa0ec5bd0ba9506e27c856f267e1512a0cc609076e4c9aa0bc6850a061762a0ac44508e9504e2ff85bb0baa117c3d787eaa66b17842ef80592669504604b846590221eb4232540f8d7214ea99ec5bd267a18528eec57d0ac51fee8ee87faa81b18c42df861487870f0c1ea802ea38b005c8e2540b80a602ba402c7e710095026048808f0c7a18a448e52278122023c91354078d5a16fc87554058d3e0b141b393a89c7b09ac71e54038d621b22a00c5bb0d3a43aa9ffc6930a894ff62a886cca7f702440468572a7f30e4c8c253f78a9e1b329fac4c90b6d4fce86c86d6a7d70244047926b0116009c00a93eaa7e30d9c9a953ef87721752405c80b0f7e1412743ce87030a37f29f6c69b25854fae23a847309920f92708c94727a20cc470853e98aa614529f3c20704fd4f962a393169f231a6c1b383809c23022c0468e1127a1392e13482651c9538ce71982671f214f8e048808b099a11ca9f0c5bd0bad4f7e048808d0b1215ca4a3c947030a251c045808f030637e29eec69b25eb204c41787bf25e94f6e27485069c3f02440468e1e91c3224c42b811f11c14f662de82430862186a70fc4f30ae9384670f82f51cda06247084e83818a008c0a54e1f8116023474181891c3d4f5e40886fb0cc91dfe3fb877e900f201c4084e8590221fa42ea49478116023c0468e2103123a12484c7f70c2d23fe4a3890906be23fa4a3c35b06ce251a380c7010c2d4f56048808d09f216642bb53d38122023c94253d181160234712d3b51c4943b627486ffa1da159217dc6a7058a0bec89886ff10454f3e1eb8210a79b138c23953cb8122023491053c986be452a9e3c62f0c514f16048808b08e54f0e27492fda5fa20ba9e0c6f90a094efe33493bda26a200a9ddc58f0b614ee60c28e58a76f1a6c35f4e259d12062471253b5830606146ff53b38ac216e487553b18afa24529d7d17d02754eb602980aaa75718f48ac53a9848620a48dd8334a74f07b40f78698a74b021c1418720a7474ce41aa80a8a7430afc229539f811212143f0539d852206a48d2539b835a0d1c0bb53998d521b5a9cbc3d9057e112a137c29704de4e560f08258a727012c03f53918c0218142fe8c8c906f20dc40b538f87e200ba9bfc06926fd4e362de85d8a717116422b8e00a7131a6c9c3c82b21a94e16157820ea707199c9c0c6fb103d4dbe358936e8e4f04843938072a6ff01b42a1537d893e1b8a7a1cf411e8617b4787537b87420fda9b9c6b126e54de630991b8a6ef116404d511584ce44529bac0550269445604c911523a54dce2a7858f0a7d4dc60cf810302c14dbe2a786c6a6db48dc389536b8c2618fa9b4c08f0542035a9b3c113068a05fc2cc837ea6cb03fc0818df2a6c71bb4382518180c246029b0c059005d4d7e0eb826923a51d7e14182b30ebe474a125c28303ae0994125535d813a467415a533f892e4cfa9adce7d1cfe148c73b51958332465409f5359835a0d1c150837ca6af0d1c89053558a8e15341f05353848618cc802535188ae16aa9a7d0d90da94d362dd85d6a6971f7c4205349a25e20f29a3c6b30d9104e60838176826704e400b8132a68b0f342ef53438d26177a9a0c4f30a294cfe1ce83f6a67b17543f387f487d31be428543df87be006c1f4533b90221bec335533981e602aa99bc05308d64cd61cb83e0a6671b1c34685e0a6631a542f2532f89e6145a996c44525494cae8ee8462a6531bdc40c92faa64f1e343f285d5264b1a14282532387ae146a30cc8290fe21862990c6b90a894c7e35c831a8a3313c428c531d89a616da98dc8110fee186a98cc6930bc2177c02c839907c14c5e2788516a62b0b24177531387ae1792988c5790ae1) (ReplayFast.packedGroup 6 0x1b8479ec5f5218d1d3e2028403217d07ee9a7949700da429c9a79497215e032c036806b00d2413479e8fdf01c605440cc90b103f6409c14287fd240a0bc483a923f216507ee036822d1f5200dc036806b1fbe033405e80710e0a1d3c0fd82c30cda42ce2f690b283f7075413185ff03f552c66858fe2a95f269c1578940a15f01b485754ad80da429aa54c06d00ce44646f44837906e206aa4bd34f292d529e6ac949d869a05daa4cc06b29391db63a7876ca92f019c6f4806b00ce360403685f11bad497605e801324b9519e1aa812ea873101482d534f9dc226542fb4da78a2642da4cac547216d17de77083811fde519c2fb83ff132218141fc887300d20544a4b45f78702519c7f789910c0a17dc77083f9019e02f40358067287236cc6f68d851b9e14742fa83fb1bde379ca5484e292eb36cc1fe8da68bef519c1c08975293210140358fed1fde26442fb85f50d7a516c40b934f132952966e583fd1bd125d64ba9499a8ce01ac0338d810be237a24bac3811fde2644a3383ff080a25d4a4c86c2a8cf0e047f789910c0a52941c0887300da01a4a3354a587023fbc4c8806d00ce18146ed543987f2521a853d0a7081a42c2770c06d00ce50e46968ee11dba526e2068ee2a93320643c6850a9dc350e41c08ee083bb01b4746819303ba380aa44c4f10a353b860368ee11dc63b7c2d68fef0c0a2642a1cc38107f2033c05e806b00d250e420183ff080a3bc47768ed91d4a3a0477a85ad1096138c26e846708da3ba470684831cdf00cc06d85f51cde3bdaa29c1851c514f3e90d91f483bb061442641db83ba076c37943818b4e0e049e7943980ce01ac693806d28a54f3e2d38fef070212cc0368067279e50e46d4527f80d601b40338d7b00d2350c066801d0026007c174812f06560d3c1aa818d05e209646ac8d8f24fe20e2a1cc06700da033c2d380bd07f237542718dd70ab6143ca43806b00da019c6bd8ddb287217b46ee53cfa9360e0425994a5279e17ac2fa94a6a79f0fe47f780cf017a019c9e784e32932378a9e7c3f91fde019c9e794870ab6143c6e894a9291152ae1fe8dc8a9533fbca1c4dd19bde0ff46e85439819e0334036806b00d2019c00e8013003e19b4174812f06aa51ec35c82390a8a08442ef86950b8a50e419053cf87f2033c05e8067003a004c00f8de31ada37a426e82eb26ea0ff40978dcb06aa4f3aa53c06b00ce3612a52c38100ce36cc0338381294701ac2f88d74a9434514441549b83e60e041fc80cf017a01ac033949b09c652843368238a9430fe4a4d80cf017a13740f9806b00ce08ec03584551fde019c02e801d00260ba4097818d032223d43028d851bde3584690848b0526021401e8830a93f1a4c3468540a93b019c11c549b896601b4033949b2232379aa4dc06709660fe47f79499a90e52266e483fd1bcd342e14892048703522425983811a16102c1fc8fef00da01a4a4d948729323cdaa4dcfef00da01a479e949982a218144414d0b80da01a47a08fef02a2220c27286c2870352241fc8fef00d601a402e83ff080a525ca4c8fd91a16427c0718151110621142fa83ed232a428483783810dc2221aa4ccfef07f25224a438405019e02f425990bf09ba11b473580db08ce42f4241808900d63fb4862806907fe525c02e81510bea465486390870dc2515435c947ca92f3d1ca438f38a91312cc1fc80cf017a01aca4483ff080a3bb47528ed909c61374233846d1dd2383404484830066036ca4b85f51ded525e0348e8100d63a94737c66d1d760a1402e8e6f0332458aa44c4b307f23fbc06780bd00da3b7477184dd08163b7c76883f90bfe1814a44899aa92b3afca49c4051d895246826840520c1523ea47840b07fe413aa47d041080a411aa45c0cb003a004c0c6942d069604daa2fc40d209d38a6019936d01351bde0c481831c5112ce37b840909660fe47f7806d00d2522ca47945f290e054479b548fa9161bdc20684b300da01a4a47814f1e81523e25986f7081a01b4771548d8b7a509c361548b8dee102420684b309520fe47f7806d110621a436188190fca5194a458876a64713c4991548ba1624244a44c3d70ab5521635186d4a8e316e42ea5463888a18928cac2f50522465237bc3f91fde01b425980671bae156c0348d430952376c2038dc5290e34b40a6888310d2182c1eb8876896712c425984011fde269c36188190dee269a259c4a5095212cc7f7946300ce10042018de907f6373c1fc9469290e34dc07f806b1b0a128c06780cb0cde06640a69471290a0a442d286e11b815216200840300ce3fbc1fc8de907f6373ca438d3728d25214a3154878a26156aa42c1990aba03fc92d813d1ac21cbc2b6871d28fe3782a41c6a32585520634f9476a8ff0e4c21a5183833e460aa25c0cb003a512c0bc547d819a032c1c2545b8d6a516a423c05d05ea0a444239194a8f70ba419554798d3651de41586c2a8eb51cc68681851a4951ce0c481831a2151c64229180a8df01b40338da9080236caa36c06d00ce34dc2008d2ca8d70c9c9a35137a26e142aa34c06d00d2019c6a684011a85519e0a88f40a8cb16ec2ea535b80d2019c9ad47998e061e641f7546380da019ca3090b5081a3762a30c403080237b2a2fc06d00d2100c0a88f3ca8bb01b4033842a9fdf1ac47f786c6a8ab033c065806d00d2))) (q (q (ReplayFast.packedGroup 6 0x444c0358d7b017a017400980a704c612946c7874904e212c42538d9d10960a1438f44a581d6019c03680691a86066407f814d027a465c3a5872f235a01ac6bd80cb003a021c14581d92302474c252832d03a205dc0c18d588a13019c03680cf017a1374271865b0a12374401d80431a3a11b46e24dd188aa1c44033806d00d2350c07f806b1af601742768d1d08da371423487491ba6363c3aac3910a1d1d2605e8013014e098c035806d00ce35ec1388d9d050a03a415a44ed831213b2284c45522f21c44033806d00d2350c0a680ff0302142468e846d1b8a010c090450f810e07643764509807613b606e809a8757019c03680691a86066407f806b1af60334065805d075607443a58749232e1cec40792a705e236dc1be832d067e48ac6ac43ab80da019c0c48d1d019602f40368067003a004c0c08183294e029a0fdc18924d90776349851a807f01b403381fb215e077427683ab0a1e142401f8d2d216e152c93f403f80d6019c01f8d790be2373a01fc3f90912033c05e84dd08aa138c035806700ba007400983fd1a6e36146e8866d1b420a141748755025e34840c68083007e20c46b04dd180ce17d46e8450989da077403680670a11143e0ee84ed00da019c7d4850f1b893ea68138dcf07f6379a287cdd5080e376a1d5c4ed03ba01b403383ab0a1325d46d443ab8a1213b40ee90af00da019c2878dc51a5a01b403383ab1a3a1d567d4925c8757019c03680691a86033402e801f0106037401f82e9216e3ea48ca855503020d3c0c6947b04b235641788d8f02060a2c0ec82190eaa1c4437683ab0135143e85784ed0a1e1422813c40129553d861fd8dce9cab4e04332499587fa3532287c5f100ce265469b450989da0774036806b00ce35ec6bc83fd1b0913b62848039081613b40fd80cb00da01a428785a701c606748598ebf1e4a409c8ca834b06a250b492e8f3d1ec2061472a5195803a004c097502780d201b479280e3204d42ce07185a700da01a400e80131dc63d04174812f204f060479e450f87f2142420584ed03ba42bc0fd806d291e01b4771857900da01a47a081510a1e152c85b450f90e601b4034855b0a1e21842a281c50d722134095832a9faf0bd43fe4f3d82a23ad68df80709d5309ac04e4ea5a11e1034848450980da077427690411da201a479b815100da42440358fd700d23cdc06680cb003a004c302888306520c9c097885905ea41a41a7837c89db13b420283ff03ba01a40a88f3889db07ec0ee83ff0806101447181a7091213b484d884500d601747ec9027204619b42fa90a089db07741ff8403080a033c05e83f903f642bc24488e309da138c84d44ed834e169c2a78547110621b436188190f1a142427684e91cdf04f42bf8d238faa1cda471c0691e71211e07181511106211c79e888683bb42bc1fc80cf017a008400981dd11c60f842898e6f080610146918eec9cdf019c1fc802100260f8428980cf017a51b46988d23a6aa1372471c3f911c642bc6918513003a004c09a82eb00420f940fd85791d51348e22a81fb03ba12242bc80cd019602f4035805d1d6a39bc69181a724de10147768ea508ce11b42668ee91c1a022406d81512166409c8ca8e931d763b3c19f82c306aa4a8a691c06700d2348c2028e809cdf3ad40fd81dd07f249bc202926f0912033c05e806b00d23bb47528e8108ce11b42718ee91c1a0224737526f80ce01aca288d269d6b07740338403080234da0eec06d00ce077475a8edd293634b2824c7230faa15fa75ac8e3215e07ec2bc83f900420074009851307ca04d41758ea99cee178274fc243219d39de03680690d261a342a24da78c6e21a61b1939883bb238c85781fb07f241246d3806d00ce169c06580bd00d2008400e80131a5a39dc0d381511d6a4e8c1f08e030aaa07744348e9f109a05dc04b834d10a13a7e033806d1a5a01a473b815101c601ac74f80cd003e06041a7835506a6074412c832b0e9649bc754534f869e05e275ac06700da34b40348e7702a2038c0d385a70af2032c22a846708da133476d8e030112121401990b31d1a3ad4951818124d93ad6033806d1a5a038c0348e7700d63a7c06680bd00ba0cb41a6833f05863b1c75a82f5256542ce0a890b2a0930fe447190af03f615e406780bd09ba119c6d390490a1a15bc03680691cee019c69685790a8a054435a886f10e615f4443504980ce01b406780bd09ba369c696846d00d239dc2ad86c52836512c0a881dc91c70fe40fd806d0042004c9a7943907c20f9423394531d7e522c033806d209215e40358f610ae6157c11d820b11c5514ea2980671b66019ca515453a15e369ca49543980ce42bc0368513292a34a29a7c067269e514ca1c8daca8a74d3c201946ea69f019c0368da928be412a8edc6970d22151237ec6fd0a0942ce0719452a15f07ec83ac57926fd409e07282851fbf1f848c08703000601c279ec5f522b93b868ed91f48bef0ffc202909c870352a43a794ac83f70e04770934f292e07ec20184050bee42fc202806d1e7a52427d4c01d00260d44a334f3d819a032c05e806b00d208b47d98fed1e8e00dc0718151033201c4384874d03a23ea4161866d1e793ea61a6827b285a39ac0c28f7c8bef17dc9a7949703f616c4202806b00d23fb47a3902f01c605440cc87fd050a4814178908728fa) (ReplayFast.packedGroup 6 0x153c01f814d10e606641d480ff04e2220c252886d027a1cdc3ea86a5109644c424483810afd212e01f814d110612944368845033207541d480ff04e244c440c881f102e1e343d090d91096221c36c86d509160a548c080e30bd6103a425c06d00d21ad42c7854509ce1412252c84d007d07ee36a90db2261075610a803f0042004c0a684a510e64d5401f814d094a2114075819904e21004201845900d6019c22a81fb1a4236142358de1109636840ea8041045a35ba425c14d08fa212a0eac2710726019c201840119f601ac6c2803f029a211407f845900ba368411688611ade07540089113254e083a0fdc03b03f5213608c93e4909703fc14286fc906f15b40bc4273867a09ca37ec19910fd1bce0748da08ddb474c8f493a487db147434c41d1833203fc1f691970e9607440c48e608b83038c284921507db217484f438189d21bf2163c55f24b5085610a803f07da053c13883ff006a03fc08c805d108a41d41c093e50b1e1614436888710de1a7c27485050f6e1f042b185650726067c09e872f0e761bb435485c10de60b1c91545f78312060c716438184e21014862421587f2033c05e838109ba115413883ed007e053c202811900d601742fb8fed106e142485e82151cd5203e034806d0a86033c065932f28b616921f6c27107da203c033803f023201ac6c0845904e2212c17882f51b7a25d46f483fd1b96142468f8189109a231c0c9497580ce378c25285b710e521fe0749180909721140cc806701fe017442c887f0ee603ac06e8de31096347a43fc06b00ce360414282931b3e37ac1c0866d1bd221fc193860d1105212e28494a4901f053401f4459807e04649ad806708b2203ca378dac901f019c22c827112ea00fc033806908b234fc0358d7504e201742848d1b101e11542338dab042b120c1c9803b010603fc0cc84ed01ba1c4c38791970dde1f8410a813a901f00fc08c83f9019e02f4010801309ba4f941f04509817a004c23693a288b3038c01f803500e201b4a47870323261c1401f803504e204641fc806b00d20174422884b08b23cac7e48837101e066407f905309060e4c284484b807e01a4381919304e2100c794819901fe04f2284c84b0dd9116601f806907f21c143888035019e02f428484dd08aa11b422c84ed1c311426384874d007e01a42d385ad08b23cb40ce81d10312060c70c85091df121760d3813c88b3116401f484b842a1f8241bc0210026119c87a932f07c120b67528409081642aa3d2c22d0bc10eae07f83aa894b169c252475581fe054c0718035246512ce071807088b303fc90d43aba43646da138c3ab04e200fc03680bd00d601a400984b30b6611643d28181030620dc20487550dee3d547b680a9014e11ac13a827d1ee63d647a7808908f63bf4145882c906f01b473185091ee91e96138803f02a612cc1d585b30b4e038c01a806d00d21d5403887090e9a07440cc81971df91d562c2944a88b30eac25985b30af216dc138803f02a604641fc80cb004200740098093031221341a7819302fe16242b684730eaa1024206845907c2155442e88611106221c1af883688b306240a980e300da423422c8e288eab01b403487551e7512ce1d584b304e200fc0a980e3006a0334065806d00d601a402e80710e06464c39c884b1fba3cec7ba880f03064dc43d282f1065a0df4839484b84e200fc0a9884a896709c403685090966398c2068e64918f0334065833f06f9212e2528872896700fc0c4850909660664138815301c600d4065806d00d600743a484a51fba1d540bb8343067e403c839828b24091d56035806d1fba06640a980e3019a032c00f834f06aa0964807828b240a45fc93390728e9306640718f3c896700fc03680691e4a3cec70d84a50965142606580bd003a004c0c7949d014d12ce066806d00d2007c0c488a7069e0d5412c88c71e2e099c1348f1f045a3c221d5c0cd019601b40358069075606640cb819b033a3bf47988f3f067e0e0c3708f42894f4db427643ab894e0fe406780bd0756137422a8271007e054c071803500da01a403887030e0a464c38884ed0a12386a253c0cf017a0fe41d584e309ba09c401f815301c600d403680cd00d2004c00f846d08d201c438187052326129c13e92a104b212cc79b850981fe1ffa259c03500da01ac034805d08163f8c7a090a3202203fc3aa44a781c601b406680bd00ba004c00f9499057a19b49508259094e12cc28492bb211a102c8514509a126102c85c44b385260a2c80944a780da01ac0348f0f1fb63eec7c18fe501120a3c243882c875709c401f815301c600d41d592370e950eae2d38271007e054c07180cb00da01ac034801d03a206040c483ab1c761bdc70d8177067e0d0c72d929b1c810eae0c080bd002602a42368469017a060400980a70306054c0718035019601b4035806900ba007413a827d069a05dc7b98f4f1eb23db47aa8efd072247d407f850f0e0909c60368067007e033405e801304e2129c6ea83ab01ba03a468e8d9d04f64e8c26682c28757169c033806d00d2350c0a683aa894f169c033806d00d2350c0a680eb075509c6033806d00d2350c01f819901fe053409e91970e961cd437a872f07f214246ea80eb094a07440c0818904e23472252c5a9096509c6075806700da01a46a1819901fe053409e87350dea)) (q (ReplayFast.packedGroup 6 0xaac79f4e999d32096aa25c69f15a22e545b683b92657025c9955449838a2ddaa1cc20f286b18bca16c2ab0ce1509e40c87f30c2a18bc92554138bfa1b0aa04d48317414e8e3df850aa70f4e1c5984f0fa64e3c3a9cecb6b272318f48b95381874a173a9b6c44d26cf123c983c49b0cdd4bc6849844c9e9f123c7a752c58a0205d42b84deb895237aa94dc48f089949fe1b9926f8d6e1b9a936c39d092e1132933c49b0cb149763179172a4b7071453a52378b7a46c2919c2a90ce948ae5a98f1716a1486e35a8698a42b07140df8a3aa40b024486985150a2e0e5c8e7c125005d46fe229848f08ed343e048802f025e343a75aceb5151d26f60e289bca32b181c3048c94a2f30f64978515b8d361a745cc511f8796447c083851aa247007c4b24927803e249a4aec01f12b9447e1e5812f0a3544660d68382a20b1f0c98350f78056006c09a50db8042436a873c4fb005d436e0678452a1730e9422950b3857219d267dc6b10a75186e67d867b0cfa186c3e3856899f720a498d87c119f542be2299093874a424a74cc2971d3121b6352886d28193ce63008fe31e7220f2853c6010d85428e0d5810d02f1424e1cb85dea11b181ca3b50758d4e4eda813c4fd202304142a2500f8b7617ec7424fe5900619927f1c6a90c6e1b527ecc6b10d313eee5a0836316413ea627491dc9f0700bc16c8f7589fa1a627b9c6af252519462ad853a8c9f193c3284f6d89fa051c9904f5999c215f466a4f5581da48027a7c49b0ce93d261af8c1c9e8718dc6494f3f894619d279ec0cd005d3cee1e784769e731ee440d4f378d361a7c5bf4f258c6e4e6278fc62f0ce112ce2f884b29e2f44d4787c8191035236600f88d89e13081c2f34efd840e178277cc8190d793ad60e08a0a9d530a8c339489f803e227a4a6c01f12993a960e589b09d330a8c3384e6f83ce0a7c1304e5b8d5e1b9a725c1c518b138ee15e86769c67473c36b4e2d8d3a38a62de931a896f039c25b4249850e09223d3c0370f4d38760d090f68e2f018c38b4e1b8bfa00fa70cce4b1c6537ae1da94129bc7018c9ce4dd1836a4d9a1b6c28d06d91cce148873290df1a54437474f89461d3a01ec03d1d51143e031850e9b9710148134d6f834650d26a2c62f281112f607584bc904b03a441248158066205222cc1af08b120de0d78836901f4f9440744ed807613b26a0c5fb269934fe153821e9a7306d491f4d2181e64e8a139c2a104e5347e14f90e69a3701441084d0f872e146a67dc6850ad126562a4929492eb16fc98d48e3895a16aa463c16f0a1121fe2c2854d0b5d21be1a4834d224521b6962913090bb0544685484d8d2e0c72425c2650ec9211e24d82a30c42194a422c4a1036a1b842d248318b320afa3d0c055026d1e4e1dc938c8e9f100c416470f8c6e18c464b464f8c9e4462328cde90c9f1d3c85345c1a722323a2bfc0492209142627985708a0706bc09c44b38d46456c36a44a783ce447a252c045080e174c1de4459893215b42d24437821a471a207c5cb088618921d5c1050602052a138c1b1070908560ef821e83b7193c06a865083ab3ac4694822f1d3107468f581648107014c053403f8d4a16eca1386bc803f01a413881d1003e00fc2028f46807f01a40338d48803f0744138806900ce007c1ff8994803f0754034806703a209c401f83f9019e033405e806b00ba007c0ed8d3b0106350410a8d4709ba142422a84671a1e351401d818909060e4c276870f0e721e4c21a84370aba1844a258d390202065c418816105160cb41308d3c842b0744a3441db80d2100c2028f45080a238c1fc80690a12033c05e84dd08aa101401a80e302a6129c70e41d583a209c401f81d503b610142d68069042a06747a44215880a0ffc03482151e7201a42848e1c842b054c07180350b4e062475a41db80d2019c0e88d4d00ce0744034806b1a7617c413841d580d2074403381d528d2351a041c0cd00d2019c00f80870106021469e8d0f1a7209d41a1825883ab09c40e88069080651220e8c27103b60ffc201840503aa426c01f81db029e2114138840507fe075410a80ff02320fe406780bd00d6074427194890ab63fbc7ec81a70912038c1d5918120460a4c33690a083a300fc0ed814f04e210141ff803503aa085407f85a70b5a038c2e081d083b700fc0a681d5042a00fc1fc81db08b2156c7f7840f0af239da22cc1192911103e033854b10da177c43b83b70bfe373a0edc21503b6153c44141db83aa181401f80ff04e204649f2886d0d8620643c681db07f611f41c085a700ce21bc2c28dcd034e39ba0edc21503aa1814361881f0f42205c01f811927ca21b434d884501fe09c4035806700ba103c1c780430a060edc43b84a5110e1a8c0ed8d7f0b5a11620edd0d903b60044889885d254e1b62252c03f02324f9443683b710ee07542c784599cee11642f2438189d214120eac1d50752085401f80ff02320fe40a681990702169c252855b1106528440f813d0f42444c384857f264621dc305840f006a12ca2bfc381007e053410a84a5294220843ef881f0f42220c2d383f90ab614340ea83a904e2033c05e806d00d601a426e85ab0af212242a286b90d6a181420788471fd112961c085a7007e05341fc82150042004c7f785790a9639dc1f285e108b311641738854870300fc0a6821510e6) (q (ReplayFast.packedGroup 6 0x12742d250dda1ba44c2a79c0d309b953c63178579289553be15793bf041e18bc1ac912ca9db13ec90d50df885e437a1d3c4fb07e20e9a882d1050ac553ae24c844ea9d313ec34c54e7885e4af278bc69b1e2d201e1578806a77f0abc9df5137a26e16aaa72c3b30952538e89c8380a9c31f148978380a9bf15e41ac8e5aa9bb10c487085670d0a15e430a862f2895536e1d993c0a9b318cc43446cb8d66154436554d7855e199aa6ac4990899534e31786e2a9a313a421883b30952141422f87ad0f794c063539301070113962729130a99f006401683e0a99b013411c461b8862186aa65c20d0bcd532600d80a507b646fa9d5cccf2756331a9e6c08b012202ec06493cca98f007c43254c5895a12c45aa54c38932126ca2554c18b7e18c430b460d973a18345af54bf8a96508a3d7c7af08bd52f6278921aa10b41f42d49084a9770b5c16c802ea95f52bc46654b9896243428dfd1bf08e952de23a80f309c552d641487c121c152ce1cb844ca95b4504a4254aba8ae1b5aa34c4f128d1525e31b86010cc9520e3178666a8d3152c28a4cfb89e233ea687cd0f0c0e18346454d0f99ce182c64948c7809e029a04ac57d2369008604a80211a1d118e30593b68043025423184f3258a231ca3b802088c702544638463169a29c40e28b8ca8131a6ca045451957a31540e28ce0a6cf123c97850db87ae177a714c5c90bbd118e23180951a1f436c1a7936708a600b4015801b0746343a231c09509e6118c714926d19f5507634e941c9c53025423184f30eee4cfc67dc54b19f5118e23194971c522e441a7925b16a1512602780f1014d337666e8c51038a2ae296fd2df0fe938a61a78e28a84f01fc11f53a38056006c0974e2988c6525c9d18e2927231a6c35f52df8f72504a714ce2914dd47be25485aaa26712a48f7511f80ae0f8a231c463226648ac04a88c7223d4b0e2e481ff0bc148ae34d92c2958b1a9489842018b9208042f04463812a231c27992c508c62b128b8c1c114212b16562911fa8ee3cfe53a946916a12b1653a8b51004251a2231c095118e10bc2318a6f0d3620a43f88f3f0f2629dc93f8a5e88c70d3404a88c709e615c4962842f08c62b1488f8b411696182c34d91730c5e520c915511f8796447c265851b16d3013c23b4ac58d3610bc41787b9038a2b148b9862f290651dc97d8b92958b2e2c26692de88c71a6c0aa842f0042204c3a287af16d207145a18463158900868b8844d005a008400d8d0ea2e3123c2d94b69959a2da4231c09708c6062c1d481190a351186279805900aa146a04ac09516f651249d1809522e21184a24936716f21a7435d842f27225144a5653918d3a10bc9c88b80a2df18f479f916f27314c9616883488d7f1a9435f5171a892525c04a8b7f289210bc8b8932527462de2992c5bf284e504a8b8d449012a2dd45bb8b810afa10bc19dcf3f22de528204ad44927464c94a2480950d5e396c7b9845307460e9419d8698812b4c9493f8095172a2e7c3c98b2a812b51249928095295610bca56862f22e152b6229839721b60244374837506ee035c268867501e211da04ac095264952ae35a9292a9531a7c89a541da21a5072a53c3b9076e3192a52c3b927813a967528a62a94701641f254a18c7a527635486d4a93713a49e0549987724c9aa4bd3670b66133422754958da6083aa49c11f13dd499e8ef9266a747424c9b384528fd74e8c3f5549182e60ddc2b8948f8d1e1b9aa24d4490d6a20c419f86e6a2e31a7c2df9170a1cb16ec35290e4a9071ba4371868f067e15c2a28c62f28a1516e1608676a8a345cca2d5449a8924c949738a68a3cb479433753038bce17841ed9302a8931184a3b932528922d128efd1df0ced47968f28676a64b0d3ca288a77069e29c434f9324a8a31184a3b9451169207044ed54518d3e10bca4181c528a22e32a45d33f0a75520e0e28b92a7831a7c9e04ea59d4a29b237ec0ff0df951f616080d6a8ef13342d95439a87221a2a37c6970691483e160920ea8db06fc4f25469838a2e42a33c4cb0cdd517e266866ea8971abc371542d8c5e45c292ed42d041d11862308095a266025493f842f16f62de4591869d0f2649745bf47938d5a1a7435fc5fd0d7d025604a869f069e10bc5338a710f2629ba04ac461069a02529b6c6af259b15643634095885e512c93f832d085e025434f92cd26da516e5cc85bf10221abc3fb86e30c5e1852966cb7116d64976357925d0dc5025634f913510324b3404a90d516514b36a098b6a88c30d3c2308a6908c22dec8998461069a4b32a29c051015d4b3621792cca64b10bca2852cd95962d9c5bc80970d3a45cc409862f0f5e4b32230c34f08c2514a2ecc813105e1efc3f393250bb14b0e35292c2a8a71a7c2178a7728a229c2230c34d08c210bc899944aa8a320443fb8f3ea73b05542b8536d8d3e1e4a230c4612267424c9b64f3f8b7e18f430a47938772204c8b987af0c5e1e4a714cb4b038a2e2a3c9d13308bd1da61138670812b1a7c04a8e2888c30d34230475189a619ba230c42f0ed20cb42308f3f012b0ee434f8813105e45cc3d787e7051e118c3c98097012a075c3a8935e9e7f10bc34f939d16e5118634f842f16962dac567809710261ebc23084a3038a16cc5c547698d3e38a430c86cf10262dac567862f0ed21ebc04b826d08c2) (ReplayFast.packedGroup 6 0x561ca72834f2b6a3e1433b84c70ce2196491a80d1223a39140c9553f8af216c2722c17f0b0a3912a72c34f1f0a0b049d6954905764474ac3954d2a7e56bc0c9808d29c956be1a79549223a561c7c282c1275a4c640c9817f035e1ae4a9d90fb0b65553688e9587069e3e1416093ad2a920aec11682270bc21a543469299002a004caa694e5a9ca064aab5c35f041d55360c9911902fe05241905549858244741a793192b5e08342ee81ff045e088411683e105b60e5434c93ad055656a488e852d2b0e54b60c98d2902aa27b44f792fb1032208cae38791071654b44f8c35f13e153960b480d7098e161c2d953879e6e4e1caa64f85869e56d4ade8f85069e0b04adf93ad05760b0498c9549041a5394ab555cd836a0e0aad4d061209a17c47e4554985760b0488e93190bc21a54346929900ae56a432c942b29ca15bcaa455a9ab6256a4aa455b189ba19ba7c2d5b1069e57342ee93351f0a56f2ae6c5e10b8a56f2ad8d11d26320d3c16095bf057656bc10685dd03fe0f8499a82db004e480c35088d927da56962b78575256206bc06b53edab4a4fb460a55af8576178434a868d0b924a6410f804d065608eaad4d4e50cde15bc24784dcab4b4fb4ad24b89a26220643c68b88ab2b1a54346955aaa93034caa4558780ae04d2a74d3cb2b0e00baa72d5670cde128432c516fab2a316a864c0bd019e13727fbc6b929d13fd699f84590a8539ce2c282be9a5339cc8648d289fe710c48b74f9584ca0e2a7c5d5912b52569c0f095ae9f0b56449684c159e6e539460a8b8717220d7cad14e3d9fe638f47c24f87aae219ca70cce191fea38fc1358f869c9b0244ad84e45a63215bc7a792f09c6b38d47fb8e4d04d23e5271ace3504ca09ac7224e359c6a099c7c54ad586c60d7c56a55cb86be0cdaae4d569283d571e3bd8b33239a2c7a598c35b166154f60b6953cab8b0a5c12e541f89f2507aae1c55b281d570614b829d0c4d56fe1a795b5ab6a4b42addc29704b15536aa695baa9e702fca7955bdaabe5556ab88670982b3044aaa949b182956ee667949b19b156e60f0825eab6f06ac086814aab6b171499a9590ab6706b40bf4865ab5a2192ad8c397005d569666795a519c956be06a8258ab5b352469981511cf956ae2d48ec8ab531714313862b0c86569e849844aaa9b553465a4d49829a054c6a455a599e6327465a94d119b1568e2be86a923695686abf8ad2ab3f0e8c225559d8d521b62acdc4cd267156661548658a3c3040493b91e106d9565e24e83f6aafb55f458d5595984a0d6c5f446518d1a1a4c3285593836a169406a8382ab231714986862b03c255daac7c2c9283d468606880d507ee4682ac6d297287619caac5c4fd022d562682f86d320c5561e280816d2b0e53542ba55878ade15c4226816d222155b60b485708dfb022424386fcaabf19dcab68670975f2ebcaaf4ba786be2e9aac2d06320c217ac82655838fe2185a5c4cb8107022e22ac0c0c1017e0e0aabfcb3d04862e7aabeccf30486309285ad0b528c24302abdc401081a36a2abcc51d0a4a07927bac6b91ee955de315864504b1558eab184a1035e05b42d25575859a0b3c017556985a655a2a9fc06b019a54fa91ac05324690c061808698aae714b42908698aae303040618658aadf16442d9556d892a1372ab5c6b907c20e54328556985aa00baab3c49309b9437635190dcaacb406484383311ef9558e250922301a219620fdc6a303f555863408504aabf2fd41b38bbaaab70c64aad831caabb05b42ba555b83620e0aaacc6b909fa0b5434c5557a1a600bc0928516a9cb539462655559822302c1d98c04aa9b32741d98ccea9cb5534a72555386b62812aa8c05707c204d4164920297672fb41b38bb2975f0d8c1af8baeaa9f0524990554d988a15f4626554b8212042c34c554982fe064a40acde9102a39aaaa3c5c51df9539661d8c451882539461a554583b23872aa1c35f1e495506255933aaa7f01a40658383062d54f62808570aa7716440a48544aa732c7c1b38b3296df2dbc2548b60a56f128c9df443b88e64adc21d910aaa6f1504945853a97cf1a8c3538be6917f007c45f5535818202fc1c255338b7a1852a98c23d272608daa97c29b0709175e2eb882eaa5b0d8c1c5552b8d3a4232a94c62f0ec1545e1dc9516aa4f15349fa55258b1e548a98ec54d2639548e2a785b0aa430d8ca8fd1411e4954761b19384aa37450443455198af216caa8bc3b718d14b961dc92e486eb0dd432486e4a5cb0edc62f50e1a5ca1b8a267c5fb0c6248da25fc4cf097e035a3e3c7c721c1159e30a87c70acd45ae1e5916aaa2b0f1428d55138bfa4d32a69c57929a554462a49316a9ff07f4104802ea583132c23b467f8afa53fa2ebc7e7258219fc2eb550f8b421b8a91bc69d226a20a491b88030fe2199c13294828ddb0a0c376550d8582135c33953f387720edc633523b87720edc63047e3a4761f8a400d3f31001542e9128b5aaa131a749c255078a964c5a92fc05524bd5416358854b0d8d540e1ac9384aa03538441d54ff8d3a46d2a70c69d2269520e2de8616a8830abc9c2913506b2200ca41912ca83312c4a204fe589621824a0c8fe4921320442de8908a71b44349c6524580da491289dd4e1227553f62ff934ca9f70ca4a2354f98cee08bc21354f78d3a48daa7ac53f0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x25560728074926b1c24039491780d234d40a981511cfd12ce25986b111e9215635889408967007400986bb096615e442a8861124e1ae49bf8549065604d49ad488783e608e242cc571058a50a242ac7e503962152259c6b9110e216400f86bb00d60074009832b288a4d6c09a944f0a9212cc7e449039e5a05446d84859910e21848a583630d722162443c6b50fca25140e58886896717d425948e787fe426a453c6b500da01a4439c4f9114d1f963f289030d72481447347e5931e01ac03388730fca08e2453c5990a891f960f982f112aa264486a832b0fca2062439c87312aa2644155893521aa208c0df8791114e0e2c1ad834f122d263e4aa89910d4a01ac033823b03e644c440c88e70fcb1f941059513131d48161919442a3434d8c03a49559fde15e400f8955214f15449bf42f9858a0d6c17c50538c824c321b6c1a106d900f606f803c8ee701843b95045872e4e5a41ac19b2565091612288349067021441943e98d3e0fa27fac11f25f93d9635786e30552396a487c04900fd21962ef92c307851eee2ca85b28f2f1a6c3a1c82b214d191e32392e28ca316242d943bd8afa1eea0b3c05300ae064a021c35306aa1b64021834f099a19dc33782ab0c5e059c4939123003e25ac48786a306be52aa0b3c6d90086133433b82c123be4f8c0b3858d0b65059eab780d680871b647c592c300860f5c6a285df0d26146c09280a111b200ba050c08b012211d2021c6d91f16156c021801d00ce01a409a801f10c9010e36c834f1f16115496181810ba2059c2ef85c70b8a097c5c4804301410e3e04680910ae9010e2ad93cb293e00bc0828147021a03f4195837f208a4184801904d1eca3b0c81c838f07fa49dc02183bc81431b640b385df0b8e17147c591bf014219421dec3bd0f2e1d0a328d2c30bbe171c2e291bf011600bc5c4868d0d26179c2ad91a10ca2414ca4f910b042a53940a2921308dd2e2699f929708dd059e2ad86d91f164b0c1e394e902ce17745c48ff52a7a565c829c147293d3fd6346869329d2156c7fa4b8986562e2406082bb284d3fd68d08b891f0b051c2a095970a7d2e26195821f275a0b0411b4167a5861b647c5834f078e53a40b3850102da15d4222825f0db24b0c7c583c729d214040b6857508ce4cdca9e818101fa008cacb95c90ab60cac1bf90571eca400c72c904d207211f404281a124ee0a340708065230d14f618d82230641059e1a792c30a7a097c0b386d91f160f1ca7480fd0ab611540c084fd1712051c087920506560dfc8298f65200640e434c92770a6e14e43a1905f209a1ea4242855f28fd2e262f080fd00461bc4961825f06560dfc7b290031e5640e493b873d232e50c417a8fc90442087cac682a72b0914f60b385e125861b641a786112b22119c21f8f8504b214f2378d5691ee914f636c846725863e2c1e394e90ab6008c27e853d028a516c06b453da67e150429e86b92b260cac10f8f65200640e479586f11f91059e1a792c32a5a1b647c583c729d20ea408a810d02ce156ca7a86a10d720cac1bf8ff520722e24a9895972ac65612a98c54328765622a96d2c30db23e2c1a783c729d204342f0855b1fea5642a74c02f2b0e4fb6046808b03254c1e0468091018a488c9fd52a98466193a902c467260e114a864c68f0d22045a5c4cb8917493e2e1ed94ca9f0b0aec32286729e7b028423946d986aa1b62722c0ef015535162e383c90bbd092606f8248982b0d7c8da48f98bce17842e383e08db3305440b86d9258623e43388677098e35142ef86930b8e171428d8659024a031c79e4d4591f21b6433b84c70ce2305440b92c3079239146a28659018e0334aab4e4591f2151c60a4d45982a0f2440b88f90db219dcacd84c70ce20d3c96185c52aee4aa4ad348f9982a205c36c834f258656f433886770b8a55dc69090c90bbe43d47229204902f0f74a6546d9869e3e2cae28f850db217240ff821b05a607c236cc34f05763e14a748c1527da0f741e4952d024a144c288943d0b6215e436c802f00d21ae42a046d991ee23e435181fb25f6205c86c86d911aa0d7c6a2552d869e0aec7c294e927da4f9460a54e98bce177c110822d2b294fb67c2834f1f16571415d82c1182a53a41ee83c90576032406780d32ad20e0c9f680cf07920f74064956922221ae40a3931f044e0c829f6c5c903fe086c0f84f85982a4fb47c285df0d26151c28a53eda7da07fc1068f8b05760b0460a8f850bbe1a4c2e3851b024a4444a744f85a7da08b4110822f03fe08341a782c1055630541e48f85024a144ca1e95a89f0b02ac7c254e98cb256c29f6c2bb058230542f385e107ba172410f93ad865601fc11d4f8b858230541a785c50bbe17841e483dd275a07fc7c595912553236470f95571c8b3934289816d032530561a793192b6a391471494cb0bce177c34a868d0b8e4fb460a94e90ce219dc26386592b32031c066821d0642051c95454e9869e56d49f695bc982b305433886772ae2131c32c82a729cb0caca9853ed9c8a177c34686950bce0d3c15d8221045a556c72285df069e4c64ada8e292996179c2e382ab182a0b04055822d044208bc15d868d1f0a04d408293ed0b6e4a5cad453eda7da19bc2d9858d0cb14fb694b85ad0a894e1e39d87049f0b064cadb952c982b2364a74938727da1a9460a4e45a23a) (ReplayFast.packedGroup 6 0x158634e8091011e0cc41978d9129061fd43fc856127aa2632488c08f011a35c41988d508eb7244421a81cd0bde17ac2f48d7928d626b4490869d0192031c0628091004e0054047808d0706250c1af8d8d1b7235546e193990666196441d8d650eb61a4c2b0898d1c3e54b44c183e712e60ee46da4911869624426bcd46b1339244621a946b11ed10d60e684350f9f17c40638025043e0324062808f011a35c46a887cf0cb2359434a83851aee0d24198890d11f60d8c49147cf818e009410f871c886b031c012821f086a17c438ec5eb1b0d10d62f880c7004a087c0628023086a052c69d4435818e009410f86d1086a360c370808f1ae202346a88d77051a067c0488d7d0906022c68a806501021c741fc9205234603748d2471d811e35c40468d511aee0cc401380150e3a17fc1fe899d1b0235e43e6c54b07c91c76488834b11b510d60468d51033e02446be83930906009c00a855f0b061f3c3e691a30e3a0fbc21a83f907fa11541f18d789acb0244047862a9a2f35c43098d86934713c42a3854093330324062936f0b4925be0478d8a92c3072c4c94905811603740748d189197232c4d18243123d20ce68b8d6504d63622399c3311b6d073606380c500460094b0c922712de258448285ff06520c9c0a5821f1a8635ec2f68ddd039a008c00a814d1a5a457c6eb41cd811e363c0ec828b018a008c0a58d43011a35640488dd310ce1ccc43195dd1b6e21d469c8dd9039a12144194905a44e02346ac80c7018a02440118025064e052c10f89051a8635ec17a85ed1b6e37741c293d51a7256144c2496193322584912895a92c317ec9128960933317fc301899892df02440458d1d1ba6371422d80a112de17fc9128948ac33022c68e80911ba626742ff85fb12d226a4aee961927a62694b0f8dc5084e116c2658972ac3f0244045961f099611cab0fc027002a25cc1f3961d8862387c4c655dd804e005426993e308565774213561981920314048808d244602346ac80912c31586e27c8576ac3315ccac2898ca44f511c36480c9018e009491386b30cb2087cb0bcddd0bda35eab0ac4cb079a11dc2f382792485584e99f929708e55846016802b05b507761eb81dd2625583e01584ff1cdb15d4736856e8b0f10f42c3856eac1b023c048926aac171664925529d8a9a4a725cbc5fd0c022e5ab04d10d1a81581e15e9242a2ef45dc2ea52b988da4ae2b02c21f0469580e2dd8e84ac03168494955ff8c9219c2afec5fd197d03b626b8676817303b405c45678862159aafdc5450a7e1524a1d55f98d560d9c8ab55f78c8257d63378e450ce157ce7e58f2f05ea40f2af8c62f121157be1ad820e87470e8c2b58452abdb552c01755eb8d3a4432281c5750a0615baaf4d3a704b53be69938ef8a4c7006493155e7809e02baaf2c3d70a291bc6378802eabc71ad42d186e6abc30cac11b4f0f8766182c78755df89f2567aaeec3e70aa60f8a3b6c05f00c201946a141f981ca0a0c0eb803704ca0acc3b681f89d8f3b1c8fa4e45a89649d48964047808e391270ec0512671280619884870c2638745f981c71401576e27893170a2a015c88d47e389d216f41dc85d508621f8aaecd3e50a8e575e02b8514abab0d9c1628334aba71a7c4f055d1820e042c2b85033899a11ba711c1891c453f0e81985f11f85573e8d98a50ab8f188412d55bf81b601d2adec1db0ca6128437350a5854609823bcd0cf06b61de27f3c3b50ba93f6e8528fdb0bd63f9a852c5f10bda4292713c1830312389aad8d5b11c0556d670481851d213a2e0c28e8aab6306147464e238306388aad7ce0d030a3a4a795c3671c493c8613e92349adb36bc0a88f2a931f263c6b64d9f9e4205446cf55a9805204baacdc02707c5564e2e29592ab2b040c0b15593ab82484aac4d3a704b14a8e0d68347254556166ec855f1ba51d260198748aadf15740bc51f7a74e4482763d1f7056534ae6958ec7080a3b3aab1c19b1df5137e05f80d309bd52ce24794b2aab7025c4e95549802e5522aa6c2c5066d39b60d781769a4b39b40a88d24936734a44d940b9851202e23afc1d704ca1d7a3aecdfb1bea1d746fc554980560f8a8b4c02d00560b6c9014fcd829a37f27cfc087050609948b44ab5956a17c47cf85d320d12ad67c085d31f99290e02481349387270c6278a1303822a5a4e1c9c3156a06fc52149c3839607144e15531891a12042d5552d888a15d2a89c5890ae14a4623d84b8959323045644aff80b20842460c8c116062bf6194940295b30ca410588c3a5221782460c8c127122b62460c8c116060c949a348c185920c8c46088c30d4a17f43028b0115e2082c96882ef0bc2179c961811907860f440838afd29d21b0457f45d78c0e1a742eb54e98d2615c42ba83a529a951fe35a86e30b32511624c844aa88704ac99754298c6e18047c84805900a1752a13c5df2aee119cada53ada1a6145221fc4e3087e11d27a7cf4f0c8618929cbc6430c4d4d8e27e8540a3673c948d98d40a66f016472652af8b324aba484c69d12114b8e2fa85ed209d47fe02f91fea42303dc03381b524214ace047829f01ad4816241839307dd3f26080819702c5097612e825903de1892796c1a702813c2e21180f70b5a559a73fc0f3091e11a4054801b089536c62e286269a6b190433849918c82189a4c7c1511e15)) (q (ReplayFast.packedGroup 6 0x51ac0a5876d018e0054046837d112a04bc04088e1297e1d6c45d88b39df64f440a7884e8eb722240df88b2810302440458081011a1d6c6f98e8f1d123a3406d8033051a066c202848323fd2256011808b002a023444a48bb86be0d8c47d48b99ece17c47a9476d8116008c00a808d0eda22560c981351c3e52fc4cc8cfa8f9f1014416476d802a008c09780c50eda23843e7814b10c7152c8a147cf8a9601bc6a488628edb0054011812f018e03143e79423117222cc44e9143029622541c283630ed922e6045808d2b69218ea1180c7018a022c046884f1112450c42d838510c620ce1b18e248f9f0054011812f0116023444986f7080a1f3c2a888668f9f10140df855112511d6e04789470eb639c23b6c08b276a39d43adc151109d17be2f881511e610fb602f809101160204047808d1f6e3d4c71c8fd11e1a3f3c7c081d701b600cc0818405072646820acc48327f1055e0ab8159230907361f6946b039917a69e683cd0141158648a8243130d10ce12189150862244a0e6c1cd0bde1d6cb06808f134a233c4a185e90ac2248412189110eda19dc2198231101a179a2b0c1cd2c1a26942f783ed0192023c0469325086a56644d6863d0f9e158415789a88bd3250c0e685ef0eb6233cb0689a50192031c045808f0bd2194c4d48631055e3fec7288da304d208947cc45e9839a17bc3ad88cf2c1a26941f687cf1242090c2f48833044625ba2f4c08b011e08ac2f447cf8192023c0469325086a5664338476d839a58344d280c9018e023c32989a90c62404c2f88fbe8bdf17bc0e683ed28d61ccc15e88cf2c1a26940648091011e0234110822f1222090c4909325086a56644d68fdb0c7a345c3b1c5f11bb917be0e683ed28d61ccc15e88cf2c1a26942f085e70d260e3c4c6876312e610c42f782431aa51d8e1d483d72936260a2f7c091011e364411485ee8e6751ac06380bb1a460b0a219cfb50be23ff21f6c3ed039a031c045808f004a087c2198763120a34f43e7822d0eda244467b8269117222ec39988bc99ef35ac2f88d629223363c2f88d70920b0734063876307da0d3c1a58433004a087c01180150f9e08b4097808b011e02343b689110be2363c6b589051a592446045808f011a35c46b18d27120b09a4a39888a8f9f07341f68433018e009410f8d750be236a23b1c1cd07da10ccb0680c9018e031477e82bd0d1a194c1a6837d0dca1f3a219c0c7004a087c117823308662b641a58907124234f43b189428867178434a868d08661b2406380c506fa009410f8907128624843b1c35b1f8510ce06380c5011e02341a48385288e23da1f6c1cd07da10cc69e834b018e03141c288f71aaa511a37bc6f72b6110ce0e6875b07da34f419680c7004a087cb0680c50046052c482808b0ec610cc3b6cd1d0be234523b1cd9d0be235ca219c76d0192031c0488081011e023421985eb0be235c46be8d511a76361c13382830906067c329865b22cd10ce3b68091011e02346e98d8f1ab235ec6a1828b03b2099c0cf81031192474c37687630866463c0b248338116023c3fac8330fea344c1328d188feb099c1348d6687db07343fa83ed1286241c0638025043e354c399c73306b617c46bb43ed839a1fd4063802507da087c67b890d0e6617c44888d7699ef0d2c46a43ed839a1fd41f68d791cb615e4a11912d2c1a03240638025043e194c33b84a30b5a36046c1913f19f217c467b4d8391520d3c48c4d818b5a071448c834b11d135e60e687f50f9f031c0e6960d01921964012821f0f9e585a1f6c1cd0fea0fb43e78733811e02346c787331ab10fb68968e5b28461abc196960d0192031c05d8023004a2b6416d8d790ca619dc2d683ed0bba028491284dc9af3031c0128d11843e08e23fac7f51a21355605d80151aa9356e11885e09aab08c403f93330842179a688c0c7004a087c4838943011e02346aa8d1106b624841a486950bc1355610588f68eb7022c04793e68ac33f042f8902a839b031c00a8025039a15843fa8907043e1d6c6ad89431a220d6c6aa89209a23022c0478fc3046234426adc0c7018a0df400a80251aab0d2c6aa834d042135561a595e08eb71fd40638025043e03144838233128635547e1875b06f935561ad8d538eb6248269ec0c7018a0df2688c27f1c32233a3fac0150176489403f4561a8d607342b0899d0122023c3fa86290c5e344447b4961928625844424d1192860d2c49089ad06be54049cc47f5839a15844d680c9018e023c04689a512861fd4992892106be23dc1a888cf0486196431e90048feb031c06283830eb70d2c47b45e9844a38f22b0d46b086a267449089430bfe17ec4b489a927a622144d285610bd2090c46782bd241a25822f4c99d0bf626a42ff89690bd225cc26595f10cdd17a62f7961d0bd117be048808f201a17c47de45e988aa26740138015011e260c1f383b9200e17c47dc45618116023c1158229044a09fc46782431c7910d6047808d0ac10736047808d086a1d6c0e6856186e64c920e6c75b086a073404785ef0be217ac2f4946b133a24842ff85fb12d226a49e989a50fea158469e8d111ae134f612188cf1a470d4447b4d118da20bc4048808f1b2236346cc848306221b8469e8d950206067c2af85831a463cb23fac0910116023c0468d531a22356c121961f119e355cb03845b12e5) (q (ReplayFast.packedGroup 6 0x356213bc40d105a152c337867710fa0f7c22a82771f4e13b41f2839b072e11cc016862b04ea2202276c0e300ae014c76e8e6302a63b84276488187be0f941cd839708e655dc07892a084ef016413b83e5005a0e6c1cb8aff069655da43ec67725a208b4825487984424b44a35821f003200b41f2486b9bca10148544867a6de214c3588fef0af21f940368069003e25ac2be854509f2254a429d42327a61904afb944b0cde15e42d68fee8f5f1a6c10745618f224742219c2c506b64ea20e6cd650d260e3a0c5c081086622ec0c58433010215840e68601131515862b0835110a60cb4b0684330f5e0202429c85306960d4c44c88671219214e468834f112621f446a418b90a6062c21980810696180448f418b8316214e21988fa8317062c19685612c1a10cc04083510f5f1804445474584861cce1578778831710cc0c5873311e20d4c45747338c0202020c5c119065a1584040869b004600540c0815b025e04c41a8890510261d140c5873310d6025c4294733920a1574b0681bf0f5e0d4445e4561886602042b086070e6622bc44e88808e670d4c399456188662284459873301021a6c045808d10f222ac0c9811902564f0c2b04879886621e444ec1bf1139228e274811f0a0d22862198081011602340e68193113a228430388c511552286045808d039a064c44081bf115d222e045808d032622bc46589468ac302044bf860712f110ce2198353011602342198193039a020434d8023002a23941aa8135116e0d3c468856111de090c40887f7111623ac48288dd086225d2445c56111de0204048860b27b2236c8b588dc8ac30204b06856090fb06fc42b48678696228a219d3cb08651ebe49d8933125a2304486443390ce10cc3d788a110fa0d441a580810d3620443fb88bd127624cc496893927b2243243ec86708661ebc450834b01021a6c1a8888b10221fdc43e81bf10a521f6452887d118922960df886a90fb22b445281bf10f922b60df8870914b4f64451c1bf10bd222e45288991156228c456888b0b7a10c4121931a918b06fc43c48c184862302450c34b01021a6c048808f250a18a448a862f0d46455c04085fd12360d7c49c47af88661cce04085618bfa23aa219c86700460054b068433025e24fa219c4332c1a219c1a88561118a213c45188ad08621ccc047809106a2222cb0688ad0696226412180810d3602ec00a891100fe22846c88813081a102c3d748c5918a214c0df88bc918b0d2c46288c910be06fc48648c9848621f40df893a918b0d2c460886b037e24b2460c0910116023c04680971c863884218815b1239158643888a5037e24ca219d60d10ce008c00a8131127e0d2c1a88433114a23142b089468867219c00a8023026224fc1a580c50122023c219884f1132228c456888b0862090c755814d1e323ffc191814a88670d2c045808d128e244c494843312f625c448e88c9023e025c0ad8df288670d2c2198431118124fe472889311ba23bc218891290cf0244045847327c6132c49f895710ce070445049578c0a02022fbc5f72b6924fe040860512ad24a6040887110d610c443e960d1251244e048808b011a476448981891c5524a62fe8878922b02042fe89a092270244045808d23b23a3a488c3d126864fa2482c3d7014123ee04088bb8c0223c2459c0811316181c4c248a98aa6145a44ec0811272181c49f41cd9c3e008c00a8d4a810302040e68960912b0f444ca476781924c1a040c081004e008c00a8025244a50f2399c89d039622a22f7c3b907d10fb613482671d2d07369b781cc84db1a748b941cd8192031c0e6826d135217ec4ce960d134a194c3188761135a241c06380c512860e141b188691a124502136c1cd120e02040138015004a008ca1e8091011e09b4b0693d30c5226744d6862f0d3a546c4a1426da7c625cc2698907011a39cc4c680c9018e031404889a50862250c94e89ad070a19641b1863d20f5073647b80810192009c00a8025004650f406380bb011e0d2c490894306a2233c0e689a905860abc2fd899d2c1a269432982430c623fea0e6c2c906a2233c1a58921011a39cc4c68091011e4f8c26981cd133a1a7413693d30c5226b431786a906be455a136c9730122022c0138015011e00944d285cf0862090c7219015284211741f39008839b134c064960d253a4792040c3ed28d6250c04083ed28d607344c98353038a22c20e6c081069607341f6946b12420c8c1a888cf00de17bcb06820b134a08fc1a9824305561ccc458826d27c6025c4b945ef839a01bc4ce85fb0bfe26a4aee896887db02041a580c7018a009410f837d07da24844868329288e248c45d8fc287db02041f68afd12850fb60638025043e02041a58e83039a0314046837d15fa241c162835b11721d9c44288950bde0fb244ac081011602341758193276a22c23b3c9070d5a031c062808106960df4012821f1d0607340378091011a08ec7e2820b133a1a742dd9219131a43ac27385748103073404088f684db16fc045808f04da39043b385eb2b051db60a88f228eb7053c75e40818eda51ac46a875b069e0314011814b018e022c00a808d025e02041c286af112a213c37b840510ce4b340e28874912b01bc0a98d2481030054011812f018a052c04088e1297e22540a9888906c6216a44ac08d11651d6e46a80c50046) (ReplayFast.packedGroup 6 0x22964e28a53023e2b2a02dc72d09f2127c15395e30cb24c2c1ce933f00d619b411082270452016c69f8019108210b4294915080b713e4ab680c502924c7c35c853f2ad2104c099805a90cf0e247118eb088bb4e2c76a445b88ba3b9422d8e0688bb117422b8e048e5b0654153849f0cb6578c32c861124d618ac34986950d1a0e840f583f7043e0fe491282f102924c7c29e8227064608ac33b841721f614fc2bc81af06922294433872d006e038c03a87032386464c8f68f1d04963c52396cf931f123e747838f4d131e1cb2433c03910ce038c03a87030e16464c37a91ed1e06209478248678072219c07180750e061c2c8c986f523da3c444128f1290cf038c45691b910ce174c81748a59b2622cc45b88af114a368245bc8a51b3522ce6b38d4f131e35a41c4833113f922be2e98867115b367c452c0e92371219e8ad8a4713fe282c52486a31829210601681eb0bc20f9a419c59325251f5e22b92908f9306b408b4769872e0f92147c28f26d51b6e4f889f28a0f524c53b4341aa0a020442986b10d8e1b242d6850728d60ca429383410db61da45bb87c91462072c61e47c98f9228243eb85ff18511f5e0e08a8b069e0dfc5d98ecf029a3cd23e4c1cb13c11da66218a35039632ea36dc6b10d8e02042d686c90652214c36d876886831ac436380812a0a1b2428e88672c1a4b442e29287041a4b0c103822d0d3219c4a138f8306820e5c315476997262d4c0e589ee8db71ac436380810b5a5414364832928d6141c251857910ce214c36d880d01ee3c2c119943f250e0284338941508ea1f2c317842f08b2064c452876911be1f2466881cb146d1f2627492ff0ac51da63b484e90ac644143e287c9225e21041c08869076e2f123b4c19314d620cc59246db8d3e1ac436380810b5a1b24194946b094615e436d82ab045a4b443b4913f16911da6a2c8b27039616ac4fb94e10fb11b6e35886c7010216b43648523065251ac3b48507094615e433882390c5e34e4abc86db069e22943eb8a6d13ca2d6c593811f06c634aa36dc4a30db60554456835504fa22bc3eb8bb517de3cac54648afa93a21043ef88af1c4a16ac53648af8b5622aa456c35703263c849438d1a8db722943eb88ab0db620ec3bd8b39239a2c9a455c35f06c62eaa452cb490faf16ac3eb90d9293922862d2876701ad1da635886c90ed21b1c322851d22a251ac10f489d822605da283d46b01021ac4364889905d25414099834f0a0e015cac391692a9617141f2489981ee243a283d2870d621b1c364950505d204cc0c6834f010216b428e81190926214c44c8019002e015416d85070d31226694386b10d8e1b24a8282e9026606341a78355010216b428e81190926214c09a80292a960844283c5070b4a488ca96861d228e1372283c4a30af203442cd821f04720aac2838b49172651645e98bab0d3e55aa283c899113a141c51a945913e9141e2d587d90f1a141c27489e2913b072c44cc5ab0fb253845a5488186c62e9a416cbd718260d6c62147cdab8206163228670810344249b787cd250e0614337862f0af2214c2a58081105a214c4408c891132288a440c66f0c5e21e44408c790d5213a436a883b0f8622742b148818cde18bc4408a190d5213a436a883b0f86477444ec42f08dd22060e081cb15120d4c5a0482d905a21e663788ab142d20b64168879110231ac1dc8c90910322741dc88811429227663d8c630d521b5441d88410f861f7c9a88fa891030ee40e58c2690f348ec641482d90f2220444e88a50da902062a587cd250e0614337862f0af2214c35d87db105a02044b6895112b6252435483b90daa4c9c41d482d8b3619dc450866e8f9b19bc32191df0cee219c3e6882d035e51f2416d36f0cde0ea40c2862f0af2214c416854b10f2229444e86d5110231bc455c1cb18512296354889d991222660e58c36910320ec3c6838118f2072c6154879942e288c50c86a90daa4d241c0482d910219ba0c2c677105a0614276c0f504ef013403f4185a3be19dc13b818509da20b444c889d080a10042a588790be235fa450c64323be219ca3e4899914209dc0c28899080a10046a34899914209dc0c2889908063532450c67704ee149c276489d90ce19bc33b8277030a13b441687cd1132100c44e8dc105821f2a44ec277030a22642018db310ce19dc13b818509da20b43e68899080603ac23e82c1044e441c6c281af103a358244cc8670cde19dc13b84ed105a1f346f380e320b6516c88387cb036606bc8408f451ef6054444c822d1f5e00dc8c648998cee0bd41138fe8905b09dc0c2882d1b96222c84d83ff1bcd222e2018f60905b19dc13b8185046620b482d83fb208d20b61fe8401208513b695486cc84ef148c29986c6830b0614433866f0c86477c33b82770c9e376c41687cd09da51f23e6c015004e58343e644ed830a42ac13b8ddb01ce19dc0ca81b3036a3d0483b8151209e089ca584277830a19dc119904e830b19dc0c280f500fe08cc0269041080e412a0c2c66f0c86477c33b818b10a6193c13b8dd5080e3714445936f01d6169442281b3035e152c6db8d431ab221e40818d7b09da0bd423d88391ba61cbc31094370e76363c68e818524ed222e33b866f10ce22040d782c1220d220691084452856152c43ed33507bd13b62d28845036606bc6db8d43103a)))) (q (q (ReplayFast.packedGroup 6 0x3446fe822b044634347068df500be03944d0870b1c161bd44e38dff050e4e7c702838910961d944b88df904c6383c0f395c6938f25e48c98195036206b46f89365027925e638180e5131d25c6144897081cb262c4bc80d101ca47d410a8df492f31e9c6fa898b12da343401b82f101ca01c43819193130a37f418389791c1926160d881ad130a37c24dcc8db1bfd26ce23f91fe934306cc0da897992f237c24ccc48b091a380c2918e0a931f25b4686498b92f637ea4bcc97b12f1261688b8df292f326147078d0d01c637fc0ca80d301a237ec1438389130e0bc44bc919f0da21bd415b865b0cad261e6868dff07120a1c07187a71bea3b1c13290cd1bf1261668680e31bfe25ec6fd865f104a1dbc3d3870712ff47d46fa497b844e37f24bcc0e30712487c1b549718cbe0ada4b0c06d0316035c15289611bed25be14382951bf6383c07c849524110d8625681d306c2083a4b6c22b1bf925860c585f10bda380c9238e0e92af0cc40b249538cc23d524a8c9291c15251e6f883111bfd24fe0a8893b829637c249cc029054a236c10f49339c0e24b620b8e089253148c704491f8bda383248ec06701ea035a48dc5ad1c112456196818102ed244e043828d23491c66142828b1bf61c646fc4911a4064d82486cdfd060e37c247dc4011c1923c62f88e0c907b122441e8e0a91d7039c03a48e59bf608cc6fe42b584ca0ad246ec3071bf90e8e24c83a291b70c0c6fe48d59bf24d646f948c588ce52ca420c18b1c1920f6241847d1c0a381c0489210902b08c46fe47ed9be214d470547a7844637f2382c5eb1c1917e62938e088bdf1b841c245b5832e56dc6f944bb8bea380a1f5c52b1c110b1e41c91eb26e104de06b86472526124c33a40ab858219dc07b823e80b704dc02d81b5244a02ac109c54d09a616d209bc05b054e127c99f83f7005a0e8410f862b06f61962055c05b018a0a9c24f806b07e202ac1bd8659026e1a4c28f84f909fa18ac8808213043600ba109c4cb079e01ec216413780b606d405588b3082e04dc1108676826f016c0da80ab1166106c181823f00b602ac1bd81b51166127c153865908264a1c18981b107e207a418583590c5e0fac10982ab115a16e409b83531e6e456479b8b9b226a083c40c941318b504de4e186a90dae20f43f685f881570fc402d81b5036204dc35a80ab03d313c4afd40ab87e2127c02d81ad036a04dc32093a1054e34fc0f581e90052006410a82c7115a02ac11388c481570a9c1a88d3f03d6006410a805b035a06d40d880bf2486178442080ab0cee0a9c10a83f9083217bc08c95ad0bee12ea2f7c5ef1c6a2c149ee8b148bdf38d43828ac90bfa17bc5844705a13a42f47be90c51cd637a43d38fb2897712ec71a89d30bfa205225dce35139d0b1e1f882c7045243e433b42c79a7e00a400c8135017e016c24f813706560fc40d681b50c824e8436882a703d607a40d881950cb60f5433682bd25861c140c988ad0156115476184bb20a23d8c79482c720b112ee075905f0b5212ea382c3f1014e1c1423983e68e0b22b42164137893e0a9c69f81eb00b606b40da86590c5604dc26582bf220104de02d81ad1a7e07a40f5849f054e19643158029003206d40d880bf0cee089c15e822906fe0d2c1a78705026e22b495082bf085a0ea446a8e231d0d235669489b3136e270498089b891a33d2462848c99192232c70d916e91972f84629835b183d23265d78e1b116f22dc5db836717e122de1b1835f175922b6294851f0d311cb63968ad715be0d9c577472d95aa2b741ad8ae489731b6caa98a1287ab085411f405b854e1cb41ce933f093e578c32c861d07aa489402d92730a9213c438291012b1e0d2ca219341265e166c2b883a9082a43ec17481ab0b5e12e46b689c30db622b41b189fc8db71b6c4fd44b9a10a35b451d8e1b1481016e153805b0972006410f832302920b2498f44b9854e1cb41ce849f2bc6196430e805b069603140359575097234fc10a8029116e23161a9813105dd22f65d7916e91772ed41b38bee916f0a9c035849f0e5a578c32c861d073a4cfc1ea805b069612e410a80c52aea34fc01492250c5e08ac113867724860d4420b91012bbe4ce42cd86992ada14e40988e352b5a271c4ea89d3139e27242fe8f90915b0d9c36d44b9873a0314aba81492b1e57247ba852f06a605f40db43d5818a01ac2f085df07aa085411184b88e0b4cfc939854909e244049a0932f0b360f4cae8956d025d14ce07191bc88d711ac13482651c2d11ae70982671e05016e396933f073a0314035805b0366148c2cd852f0a6644042659243044e08a421683cf01521c1204ec5390d31016e396839d054e4cfc062806b0cb6016c88084cb2c0e490c11082270452027420985290a3e14ac2358705a2a234fa235d31f05a255a423b80a506ad027622a83f9018a01ac216846b079e027410f84b9829202a6ab4931e813b00a4ac38e5920063b0c01d8daf01b656fc382870d0e221ed404e82691f5a3ec423f84b880b71cb424f82a72bc6196499f80bf09f24c2cab6805b057a19dc20b88b31a7e085400c80a904fd016e39684f92ada127c15395e30cb24c2c308933f017e196c056805b0cee105c20c88b31a7e085400c8029026e22b2459c149115f1ae429f48ad9c6a22947568d331d3a3ae470480db2371) (ReplayFast.packedGroup 6 0x34343b891130e121cd48ba83f9067a1dcc0028dfb01621c82002c3f9067a001403a477392aa001600282188ee302746f88771034e25423b8c09d1be203f40a04721813a37c4030833d01fa00ac390829b052e37fc6fc81a5010e46ac8d280eb1c0e24b41fb4721813a37c419e80fd003a008c03b80d71012247406c8e071a1a05440cc813b0ee6444c0008709125201ca36fc97b1bed17e623d8e0f1c0a271c4bf4439893a125c705855f1c090ade95a8e0c83471cf43ab81d902230bd410c409d867a03f4015810d021e04446f98085056e068c21c8e0f053a0aa415182a71bf637fc6fc8df701d20cc403185f91c0614d4705809d1c0a35bc24291868bf30adc21c8e0f054e25e221cc2b7087237ec14c8538887310e41f5c3eb1c0510e64e48df70872343402f810d1be60adc1528dff01d2068c042833d09161c8437a838901d225c47064439821a37cc15b89c91bee0a946ff829f1bf20cc46ff838901d21d7c1128df4834704346f981a308710ade15b89f08a73247c6fb42b780ee0adc6ff8539028e0e1229cc023003a01dc29c80d701b20adc6ff89b91bee018c0868df3010a0444087833d00561b4436f86e10d32382c0d185f91c0a12142af871f0fa2160a2fcc61d141514e64dc8df70a72380c24f891f1c1d14e62fc8e07137237dc29c847900c604346f98085067a17d470784a10936382c70281a311f6482a2fcc0c3056e37fc4dc8df7004612449178e030bea383a29cc9b913ee383c6fb80eb13e910e62fc8e0a86db104c70442b7937237dc031810d1be6021419e80fd005206844f889f7056e463c1b68479093e128424d87231c06382c70287a90abe35bc1c9833113e610e21b6c023003a01dc06b82b7231e27c44fb810d1be606844dc8df70222043c07e802b00521dc429c836d1c0a27fc3d9910b1bf215744ab436d805627c429c89f7021a37cc0d089b91bee043c0888023003a01dc06b8771056e1e1c8c780fd005233f43c287b30cb237e436886dd06620db434c816505ee0bcc9d9478580c6184429b86990c3e1e1229cc9f113ee04346f98085067a06844dc8df700c600ac08781110046007403b80d70ee21c8c3d482b7231e03f40148e0b146a38142af8d6f066237e43d9861f0c221a6421c83930a72380a51acdf313fe282e2b8845293ff018c30886210f0b55146fc47718ee2382c24484851c06381404ec78501391dc629a8e0308fa381c3b884831c091dc651a84d1285614dc34c42b793e227dc0868df3034226e46fb8063010a0cf4015871f1416382c15b847d0a6a380a15bc02b021e04444f8810d1be60684042833d137237dc03189f70e3e008c00e807708f2282c70587711c0e484c6fd8389056e196c4ff8e030906381451ac6530cae1874511c6dd0d31282e23f84891c0627fe499943a93ef0074011807701b203ac06b84951c0d27d67038491097527ce30887b31bf127c670789b91bee27261f584ba93732374014821e867b00a4140833d043e0cf44bd8dfb050e26e24e3c0291a7e1874aac49859ade38123cec1410f3a48124bfc2c10ca5129e1a684a706910cf66fb8291051637fc6fc833d1bee01dc14082911bfe0a2c6fc82931c1e00a4130861f2ab20df238cc2931c1e01dc24a871892df1b7c30f86988f2b1b8c34686248f0b126c30e93a08b6b06a42da83051bfd0dae240848b090e381c7018e0501222022037c6d103320bc406c80bb1bf601dc037815101f637f41818dff12de0e241b587850e0e088c4bf44a5850a03a424f819900c6106c1fb933f0a460e341ca8e051c1638049cf938b0f2a1294706484b853a472a03bc9851a1a01dc1fc884b1c0e02fc03f804d1c02101c706498580ee212c7038929881a383203bc84b1c0e01dc23f8e0b139203964948e0280ef212c70380eb1392380c03b8d0d01ca065620d8e0881cb272470180d3017e0fdc00d807e80ef2724701819501a601dc4f983f7267e0e547028e01011227c203bc0e51bee0a4410b8dff138e01dc4c249f39c12272470180e51bee065406980d10826383470085ed0072383c8ff8087011202146fc8e051be618840d695e30cb127c601c91fe939303944bcc8f11bed212e706884b1a1a03946fb8979083221724bcc84b1a1a383405f807f003625e487c8e0290973834071884a931719b4271484b81ca37dc425885d8be2380a03bd17d00ed212e0728df710ba382c42581950eca3814044898b1c12271c6ff8de30eae27242958df093930a4417a8219001e1cc24e3c1b1136705446f8498b925a1d9470280e51bee2174705884b0bda383c4c591f1134343ec700498b811203946fb8063032a034c05f87030e121c1c8c98739273e1d346f1828b050a37fc6fd81b1035a26143368df11be6138c9b2855f0b4e05943bc81d2909702c442e8e0b091212147018e0510960fe499f484b8162217470584891c06212c38184851c0a0e7403a8e09006200e420b8e0108ce4d54a79485d81ca37dc0ca81b3036a37c442e8dfe92f303942f88df69097464c05880e51bee06544bc8dff1096382c0d9885d1be125e60d881ad1be24d943ff484b890a38143b2c92d267d06ae20689b281cb263c072819502a238240718df11bfa06c40d581b30446089c6ff8df31c1638346fa8dfb050e021401b852b1c06101424491fe81cb262c0748979032a)) (q (ReplayFast.packedGroup 6 0xe0018e0700d601dc248884101ad07460018e0700d6383403b818b01ae12542f58e0e83470da46fe400380d60c04155813d1a1a01dc706818b081a035c0d18e030bd6383c11184a10936087c7058e0505e20744486879d240a000c3cf870d06c90ad614182b486d316d40d38df086030c046fd4365880623aa180c3011c190c5603680d7004e0fda180c6df031601dc2f685f11c1e380c14e9244848b00bc1ca839d1c02381420387d6827b23941228e0f123e04f2122ce0d0316019c1808e0701ee01dc18a849101ae03a41558005054e0a8c1548df71bf237fc1c488151bea1d743af824505e20cf617a893a832b06540bb43158602381c70180f71c1a062c03380770be217ac6fb8e0f054e472a180c13d1c1a0c046f885f107d50c06706885d1c1a38246fe85ed0462383c2528df4851f148c70142239c1e126c70284a11c1623ec1c9808900ca03ac23c81e71bf20a0c0ce9188834737ec33180e9093e125c7078e050346077c0f38df526f237e20d1c4971c0a1274705849f1c1e03a4002821f03a2263c20681a283a3069c0d489468347017c044828908f2254c8ff938b00620e548884195865a0da209fc2f1027d03962e285e4816b052c290852d060102c603b806b256637e438586f50e061e8c02f818b01ae482415382a51bf6383c6ff80e90cbe121c95d897106ca0a3a04ec19d273d01be6868151016202d405b806f00d637dc04e8dff1a720bc48bf409d816202d40358d0b1bed01be420807700de0a74909406f9a1a37ec006847900ee035c0ca8df7013a37fc0d1806f12360bc41c48d0d001a02d423c80770b4a039435c855d09f24d946f991ed22a21cbc39a873b0f120594918832d1bf2098430f941f05fe37f20d1cd0d02a2261a04ecd0d032a37dc00686e103460274072c4591c0a120c072409d80ee1b8400693651be6027419688db070d068e03b92bf0629065600680770ffa3f5c17885ef1bfd027605a88450aba07443ff400d854e0aa46fb8fd71bfd001601580051c0606546f98113022a003423c848b0912120c23e8e0f1c163814703856d08a6187434c86dd12361162006c00d06d637da006c00d053e37e4043833d053237ec074809d1be201841528dff034a46948cb80fd23021ffc7e6822b1a1900360068e0b013a37c419e80fd0052088c1f78e0f0346087c1788731034a24e46ff43ef800a0c4e3828e0284470074011807701b203ac06b84931c0d0036006822305e200a41b58df7056f0a9410f422386d637dc00682a5013a37c40d381951be60454089833d01fa00a41118731010e02246fc8e05068e39bc10f862306261a62111c0051c0627dc29c400d800a380c00e802300ee17e46ff800d01fa02746f882231e5a465c1b58df7034e06546f9811300c200a44898df9053e4c7c10f400d8446001470180fd013a37c479687370f3e0dac6fb81a7067a089c25d8dfb07de03a4006873084470dac6fb809d1be2069c0028e0305e225ec6fd8dfd01d208ac11184bb1a1a37d401b82b6897708ac70684051a19068e0ca8df3005600a404380891bf2068c702436b800a23c470141a389361884130817508a506560ca84bb1c1e02746f88085000a380c19e801d004601dc14e89f70346035c48e80f91a1a381c0a8847d2305068e25d8e0f013a37c40cf8085000a380c030833d08f2126c24a87231c0a381c3cf81a2832b12ec707809d1be2067c04280051c06018419e8dfb01d21c84391879f032a126c24a8e051c0e068e1c988fb07dd06566fd80e9013a37c40cf833d010a018439087230faa1c6c8d6836b1bee065417a8dff05e2068c25d8e0f00ee48fc70587711bf20e141b58df703b202746f8819f067a00ac03b86d10b0615742af8e0508a6184492c4771813a37c403b84bb1c1e37ec0d1819505e20dac6fb82f51bfe48fc7058023003a035c074819f067a021403087210e461f5438d873b01fa00ac3b886d10b0615742af8e050c42114a3b8c0772ae20e1c310832d13091c8604e8df106d637dc0ca82f51bfe0bc46fd81a30976383c0028e0300ee12242f78e0a832b37ec0d1836b1bee0014701809d1be21c846ff8195107a1ff468641959bf603a40ca4721834603a41b58df7013a37c440e80051c0602746f8801d004601dc23c847d01ae381c07b8fd71a19068e07484bb1c1e0dac6fb809d02aa43246f8819f000a380c19e80fd005601dc06a82a9054637fc6fc82f50662068c0ca81650912120c23e855d1c16381470384530c9a472427e91c089770dac6fb800509750dae0028e03003a008c03b836b0bf3036407580e91c0e37ec425853886d70014701836b0a731c14707436b810a02746f8819f067a05541b580fd00520a9c8b2821e86d70014701809d0052122c70782a7043e0b54ac54195813a37c4042819f01fa0cf4398413d92da37da002c02b000a0fdc499895101d600ac00283f7013a37c40d3847f027a0654686413d805600141fb83f9013a37c419e80fd06d604f48c09113000224d21b5c09d13650ade19e90cd1bf2021c8ff4005800a0bc401480d5093e087c29c8e0e800b02746f8833d01fa001423c849d092e12447058e051c0e069c04480eb0e61001601583f70ee2444c38481951a1a00146fb836b1bf6382420982b71c010dae01180770e420a64904880906d617e47034005832a) (q (ReplayFast.packedGroup 6 0x11f43cc40898112056214fc24329810a4e08590e68523185c3bf8334851f177c94385c7237d0a1e08381788407140427f8202849f55d434c424d8c824aaa002c0050c0a180c2ff8cea8497162cab64245805a096412f82a3081d088e2e6807484334bbc2f141d1a5a2016494341cf8c821b920d5c2bb2bfd06a643292c325de0f0ca6541a58c8a49c20d1c3d90a35065634092fc82cb2df408f8a72827f2dd408f8a6a801f003c7278e3704ca391a09ec4c908ed04ee7948ec1029e36b2088c601173902e627895e4816f1a3498240b3a39a0d9c0aa9311229502c612195d480ef093c3154075888a18aa039c46f08ea01be07980a680bf1a7c87640398d2a1a3418c40378db612e41b1836713f9003e0078ff904d23e5a007c26b04ce3e32006c1ad0325002e14e9282801314842969150800b17042fe85fb1931000e0ed8657093618aa000c0011bee25ec0028dfa800337f4000828b1bf20a446ff82931c1e000c05e87191c0e0a140068df1027a34340a880b70166036467e80091bea00dc8fa87090e1a1d343da8e0d081a002c69c93591c1637cc2d484bd231a0d8425b400b800200346f8813d1a1a054400180d9001237d48fa8703232602cc09f400980020a141168dfa800b00041438dff050637e41428df711b64332000c001027a002c00180fb000a381400481aa800b00346f8813d090e1214002400b8002000c07c8e070012380c23f8950801300346f8813d08fa122c2448e07000b01bc7074001801a37c409e8d0d02a200040058df70012001404380851bf237cc0f3939b06aa4d5a005c00d1be204f46868151000200346f8800301b204f4686819922fe0bc40048087010a2352004c00d1be2000c0cc80d9027a343402f8fde8003000c06c813d1a1a017c0068df11bfe069400091a50eae465c0048df705ea04440079430801300e409e8d0d001200dc6fa81df0006030410f4009807200346f88dff034a04f4686805f00060364000800500ee24fc8b14001807237fc0068df10002002c0048df500e61c0c3a981110f4e37da039c00301b204f4686800500ee24fc0384009827a3434004800d1be2000c06c8151279d00e60068df11bfe069400180d9017a04f4686800505e200e46fb8075010e02240048df91c0a079c0398e01266e37d40a8813b22fa47d2039c07500120004178800d1be2069400180d9027a34340588dfb01f2381c2048151275e01ca058c075010a37cc00482f1001a37c40d2813d1a1a001403b8151071204ec0e7873503021e240ca407585e200346f881a50006036409e8d0d00be1f848d287030e8e465c0588075048a3802058c00d1be2069400180d9027a343402f800500ee381c07c8dfb222e0e2441a8df3122a14ca03ac00d1be2069409e8d0d0006036405e80bb000a37f417f830900ea37d401b892923fd01d60ef8910807300346f88dff034a000c06c813d1a1a342c09e8d0d136600361f58979000a01dc46e814a800701d47018003001a12740d18e0a801b00346ff80751c0601dc058400d800601d40d48e0280070744703800d00ea380c0368301000637dc142813d1a1a03a40028077017237e40b28e010072102412291ff0e06022400587531c0a086424b82f126d20cf46ff4165817237e4047800d00ea380c0368301000637dc142813d1a1a03a402f8077072a05948d280891c0a125c06b82a30445059603a8e0304960fdc3ab813d1a1a017c18080e9001a000c6fb828500ea380c24b8e0501121c6c39d80d5017237e403b824d1bfe0a3c368838525f20bc41968347043237cc007843902c90a3e18080031bee0a14074813d1a1a017c00680751c06125c70280890e461e2c0e88e07093e383c330916704c6035405c8df90c7e3824308851f0a5257a2126c301000637dc14280e9027a343402f80751c06125c702849d1c164e7c3b581d11c0e127c7078661104902e60e88e07001a01d47018301000637dc142813d1a1a03a402f8077010e07649d291a523d21f4c38382451c020e54125933f28760fdc7028e0f01aa184c33080b9049a18fc1af92391bfd092e09e8d0d03a2381c38382451c0201d41b68e02848b00e420488ea83a3003403a8e0300da0c040018df7050a04f468680e900be01dc24882231c1a062c06b82a31bf2021c0e891a50e0e4ad44d041d1844601d4701806d092201dc706818b01ae0aa40e842239c1a383c00185ed1bed07466ff81a9834a06a43f641ab8eca380a058c9611c19003670480b11be201d4701806d060204f468680771332383c0d58e0b08fe12147038e05001a46620d5c075051d02c603a83ea80df01bc705407592f2000e00182a71c1e0c4c0d58003054e383c18081d11c0e0a946ff829f1bf20a04074813d1a1a383420680751bea4cfc05841ab80060a9c707830103a2381c3308481053e37e404382a51bfe0a04063806b01d204f468683f900ea37d40ef87051c0638344a8813d1a1a017c00281a903561f8401887b1048901d6043805f006e09940eb80750e061c2c8e186f50496474c15a82b306ba18d43f041d180060a7c6fc82a71c1e0c04074813d1a1a383432f87a71bea46e415a86110c261dbc7028707118a4ad470040b183be0c0409e8d0d00060a9c707828101aa031c03580051c0a02c495a8e0100b200bc1ca85eb1c05000e00181d11c05) (ReplayFast.packedGroup 6 0xbec1a887d10b1e1d945a942fb838e0d541a8834d05f64eec53b42fb94c2298c17d936f14e91f460e385b08a9f13c487e851485f754fc9e441c786aa0d442a782fb038e4ca453a41c785f6071c2a78351037e1ed64f686d110151b063c693da85f7071c2a3854d0a9e06f41aa8351069a0bec36081bf13c11b06360888f1012141c08f88e10d6a163c37186e713c627644ee82a906b2056ca4d87d106f6275c3da954c8fa30ecc4ef87a9897e16ca360c6c1037e2762360c7650d6a163c37383590d8206fc4f64765837e27ba360c6c1037e278a360d3db02b61edc3df91bb10424bac19b42fb8a8e15342a781bd06aa0d441a6889f14d629dc53a8a6914c2299435a858f0dc61b9c15482fb0d4a1b0217dc9b114d245141ac889310321e341c083b3029a299c2d984bf06f60bec52f41c7837a0d541a88a630a8e2d1c5a289db09d218520dec35506a20d343d481bd02ee2d4c9948b50837b1f441a687ed0b4e0d540bb855d06a21d940e381bd1016047c9948b80837b06f44d841c78eca1f443d48351069a1fb479b835502ee1ff20deca7714c2224444692fb06be4f2441190dd091a06f40e3879120920a248e8480ba65227ba3fec7ed26524bd45c0476586aa1ea41a687d10fda1d941a8854d1ce64ab42c28177174a1ff435c941a901327b453a811f16fd1ff6099837f06562ebc4f692ad0f151d963b287d08fdb151c3b247e186c60d7c58e47d796622cfa3eacc4d22e22a523e8c7d106aa1ea41a88f3e8fa70d7c41491b523761a0cae547d186aa0d340bb932913851f1e5608ce5038a316a3e1d26523991ed689490d48f630d6caa6479986be0d6c53f41778b3220c435a86e702ee1e62232c69f076612a41f4818908c91ea61aa835126de3a943d4946d16911ea60e087a7838a276a3d1c1cb14c51dc667094a119c905de35c84f90b32582c41886e70ee20de41bd856f09364ab41d2942b0c3a05dc990802926f6173cb0a86528f3f13e42cc88310d6a4ab429f479d8dce1e660d682fe8f173af40a68f228f131ac4aed85408db71b6c6248aaf037e28f23c3ca3f141e07144df4785803e513a3bfcce31c962afa3bbc9b51512072c54d4773a85615ba3b8c4f90b3220c435a86e7243606b444e476fa8361db629392ad057d1dae45b88ca8ecb16142d8475f8c82582a3aec5a126f91d5e200888a8b071104b07424983420922188c0f90b050a9618882a4801703e4005474d83063f223a3c42311311cde35a96008e4713c4aec472181e64ae238dd11d2aa11c6634f91328e1b1a7c405470b8912460a383c1a123c11c1635c953a8e07167ca4843d587aa08f237fc05522791bd62b6910a8dbf1a3c42644c989920f3423746dd867e475a36dc6db0382072c54846db937a283231dc3b91df10ab6156863b0ccd1b661bf903c8cc71ddc347914e886f1ac42cc88311cb610dca0d466187ae35142ef86930b92146c8bc91ce822327a40888b8d03962d3231fd13509621f649eb94d30b5516762ce92928c4715f48f941118222188a2fcc69f27850e1e0ad86fe82230e1c08885f882d34e0c35e411182d2044478b4387870e548c33146158d3e3fd2306c6370d5211aa1c3c5b10c2a4b642d8838716561adc371862f02d22e742a6860d1caa1b0a1c3c169173a16c43b0862f21aa207c37d854d0c1a19920b4c169070e16c20b4c63f02d250945bd416982d218562a78b9e82d319845b6861516be0ecc4f483870c7e23b447786a50d6a44c440c878d0702142c5c2811f1ce629c40b490e08cc750245cf4661870e51da31fd4090c474dbc5cf46158a9a134c1c385ae88c70a9c11e43878b220e1c2c28b84870f23bc30a84c711da118c15c84cd16da134c5af838716f60ecc9b78b9f0af20e043db90d90b1e2e8478f948488c718542668b6d070e2dec26984a326de2b442c78b5f07662e7c34d8ba11e1e50445ca804314e10e1e30a84d316be13342d6936f173e16142c7859127ca13c45d085150d460ea41c386d908c62e521c3d36f173e18542668b6d170a16b426384a30d3615e447688ef14e20a1ca088ad1069a0ae459d815b1eba0e1c1c48b4c8c2b19bc317936f173e1a6c2bc858f295a2e82051c0a3087517e62c78ba0810302048f245ef8c6e18f467845c199ea18c467945b58eda36922c1c495131514eead2844701ae14e62cd956c8a671a7434f8c708a5b043c16d427f84fe0d3485244bd8b8a4d1402144bb888a140c280813100ae013ca0a44b98c561894151865688d720043324093812611ac70a44b78186030432b44a5ac220e7a24fc541020a54da24ec0570a26447409a448b8862122a24bc2210ce1122e3e38614890316ec9f7447f8d3e4bf21d5c4f1262e145402b83e300560e6c1ca853b0a8206cc0a583ab284111f6317960a88f30d6437544398b32103e27c930a87df01d4349952c87d748a431543d9a7e631d41da8ca087870f342f3439d915e503c0a3938e870f43cc1b6c83b0ef61f0c8a6436b9d963ae473e8d331fae3a8a1b4c17702fa06bc2b74093812611ac780826b1e210d9604982671c790d8600c802902610d76014802d299e4c0c1f2434796ba2d541dc8b56867b015c930431385d64dd2184c05324c10c06ab0913085ff493437342a583620a941be42f586b60d9c61b42b581d20e24198875e8567123c225415986ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c96351892709ca15e42a4937e8e2f24f444d87130e2e1f9238fd37f0af2139238bc1c110c11c5603380888e27249c03384d30a9a0222385c69d201d1bc63788de711ce42aa384c5c121150a8e312862b05465622378c74f0eae376a334c2c5164d197eaa585110dfd170e35a85f70a8116061bd95e28ad73dc40c18ed88a6f343c674919519e113fe5328a730c1229ba132c2651c6113ae2b584992b3d02762d4809c88f703141a5838287db1ae42a0949f0d2e0bda1d6c69d0d3e33021c4d0d30a350bde7fb86f085e7021438542a582f6045a139c69904cf140427f802e83f300ec0c39376834312b4334862f289615e4471419980ee126c969419789b219d20c4cc33153e071464241658a2604ca038c74d270e01c20b0c199032e558a09dd0cd0c4d048e3ad8da482434d3c1a440eb9a3e45b418c409d88f603ac04e924080cb02fc06984e2808b01940228a86823717f4a46410180424ba207fc11b0b0103be03380492bd9037e0b8859b057d037602683e681b713e429f40d9a0ce4b8c7e5409b82ca27aa04cc3ed0001018e1a7837e806b33d42fd8cee80233b041a58353006a4ab47b1810106a2004417882c9262a036472b803b030e026409087250e721d4c04d8273054a018c800409b830e040481b92772002347c4134099a55a3d8c0c3803b02a636b4117901d20b619dc04c903704920e248008a93272a0a8c32f905c813309cc15290010e2e3f1a031c79b1f8d00461a88353069600d47608099021e0bbc06c8e57002206c4927852720ad00469568f63030e00ec0808085206e068406e873d231e1ca438a812300c640041248331051a407444b8a79044208bc7e38dad03b20bcc17b80db0e7e004404d85c309d60eb43864063a55a3d8c042826f1a3e4e54151901d1f8e0a0482e80df00c61c7c24690570a4e416206ed2ad1ec640dc0d0927702c24004022939505461ba429b86e481330d4c1a58035255a3d8c7608183006a0d4c1a5814b251606c4af185b3206e01944e140359d823ca407f8d05029a06641a880351cae00ec0c480dd024245ec3948713013204ec0779037041e09cc133900082770d2c7cd82ef243a09a4166901d2b76400201ac35106a60d2c8d38dad01b23e6c1779315059a00d406080bf01e209641be901d200240dc1c481f8806b0d4406c82ef059e1a543488697262a0d4c8d38dad01c63b04794814d0696029c05681a300a6020c82185e5006a060c7b1889d035a20dc81b86e7006d00d67608dad006a0d4c4dd813b076e26da06cc35300a2036405340ef833603fc090917b0e4a0e248c9901d254e08847e340d986a63b040778dad02a600d4078901d01b20d2c3938f29255a3d8c0808183032e04848bd872b07121c2481b91b7054a3f1a393c0ef1d821d546d64071806a038c0a98070827736b47608f29027603fc3934087810e0a0c8d245ef81f2138a2e0c5ef0b811ff626687eb8cee11cc07880828fa30ee43f593ee810711cc041846e8917056c24547c38bfe16ec7f347a78d6e162437347a38af243c23ccc5cd03e11e2632086e28f03045409f41d7857a081c96881d70ce11d961db870c8e971a741db960286d71cc41b581cb0e632d24a368a6c8907120c390c1c10f4508062a580b883af0d541038f090cee08040eb46fd838a2902376ca19039631e22fbc6b5072a1d741fb454f895a19aa01ec03d233a46a2243c3cd250d09f64408c06808309f40208351090e141e3d389e4890f09f40208351090e06fc5a44487838209f61a8835500823a9208ac17d022a00ac13e448393b60dae0e289b085f755a401785cd28410ad60c481831c5d09fe00a959a84fb05ec06981af07ee553a13dc0df26b909d60ad87c283af1c8413f41d38b2222ca0e3c383053648ca0dec15b1d2506e69e888b082af141c5c0413f8d2a1a4c08ec147022d046eacb949e8153056c27487812a990226036842b124d0186063956900c1019654080458f32011454b40618d72462c054404586ce29ea020c5a706aa0d441a681c70eca010439193e5252a04bc07e8105020e011467f8eff0b6e153c40685791abe054407187ff0332465c3a581d30fa62762022c35506a2071c17d8041252a16dc87d92950b6e1c849f28723025e0414278878913461ae419593b880830bec0e381bd06aa0d441a6826302661f442c8858d02f60184034853500823a4476f808500ca16dc2fb8e7f04ea09f413d8721032e3b9c7568e9d1d723b5c24183930506075c02280e902ae1bb2020c34d06aa05ec1a882b5027e056c7bb8065069a0d441aa82b5027e056c470817b026616dc2fb8e7f04ea09f413d80f301ae0a047bc8f5d1eb63d44074804103ae04740dc811b0111047603289db13c206ec08e8088827f04fc4f14061869a06f41aa87d10b2205ec1a881330eca1b4417d81c700c20dfc1c1829b05e20a0415485b70bee39fc37e8e911cfa3ae47798ee7010a065c08180e9090e1cc2030c7d10b22163417d81c700c216da15ac7fd13b101861a681bd06aa05ec1a881330bee022c73f827504fa09ec079836b01ae0a0415a82a70c521bf47488ecb1cfa3bcc74e8ee71d5a01840eb8a008dfb060c77f8f791eba3dfc0a686fc856b0ad40c18eff1ed63d6c9408f56856b3a447658e9d1d5a0ad475c436b8266019c035888f06d51ff608f8b368ecb) (ReplayFast.packedGroup 6 0x31a4633952b18c50cc62708005096617cc351432f865e0cc4020863b18ce2bc46138c630bf614cc316463b8082138429983330be631d45798c290bf618b689a8803278e535a2f9c3b929350ccea7d8b5c86630cbc00286c107be138429980050d4612cc27483b920160fe47b8863b06620ccc83786e10c5a42842dc85cb22ee565c2f990908c7730141e6c6a50c750cbe1e6832f0d5e44b49d3864d00820962197c005065e1b06a3c8c68865f0f3427083df0a66001435184b309d20ee48378f710e16300c64c832f0d4a16ec8bb46a3800a51e4647466b86a22d52270cc7b18da31fc972870a896751e463b448987721c2a1fcd09f212e157c7b843cd8542010412c825d03da25ba14ac0070b8a11143158257052a099c1ed9286852b11142e2862b068654b204fc09f08e5081e057940b00a20392102c44500ea4a8c2b941c998ee545c64741a78b121a4c346856f0c3a033a0b4c1c5143503660039228819f162437140cd800e07f4a7f85cb04e5032e2e59444817b1ad4044c2bf2b6e506a036c5890b6101ae357956d05fd01a6af5934c80cf05543d84007a456001a009c55d0895001e0098007298e019c0df889e80cf0d4c46c405d8d2e146a00ec5852835004e00980070aa2153400e8882803f082c9684013a2120174009801f000e033405e806900ce2594441899b00d6072c3f28089058652bc6cf406b80ce01b400f89650856128c21483a90b7601ac0658239040a23d2065c2ab057a269c2fd88050cd501760098007019e02f4036806900ce032c214842b07a20f34251805d09c203640b489810d3e4dfca4f858f1dfa26ac4668637277d05a6065805d00ce01b42158429079a02f4067936f09c103669b789a680bb032c009805d011203643f280070396220a06cc6c7065212ca065c0132212448a009c05d003e1a949c88013034e032ca63895901b208b41038169117d0366300806b00ce4b4411c80d912b905a6003806900ce0abc6cf40cb8d4a001c9c88013034e180435e881f0df620643c680cf017a01b403384290856128c8688169019607241e584e10cca525c3178761133d0726036806708520ea40e4897681974e443528013034e01b403380070d4a180435e881f0df610ac25190d1019a02f403580cb058608e410588b4819701b403480ca82d31804035806710ee2144aa3820710f608e406cc2ab01b1004e35292f72722007c3c6801302d2256487f88d880274e44352806d00ce004ca63842b0112128c38f87e48027001c14a8013011200760e587e480271aec00f8959129a1e1402e801d0026203ca1282e9008604ba14ac3a90391085e26685b6839301a40338d490a15069e00f80cf017a01b4033895f132e10a421583a907a20f344be84e1226220643c68381131216149bf419b86b63e54867416980da019c21440e79a42064a06cc6a50c6205a2065d49f1df902ce1d492868113134ca2e405d8112017491588828113022485b935a8113022403480670a9235b2044c00701120d4c44f81bf298d0226044801d002604d400f944f298e01a403385471ad9022603480671a52531a02ed34727fa03340659447070a001ca23806d00d6007c480896b06c63f0c0cd4007924e022400393fd1281001e003893d0112033405e806b00ce017411e81f30586081c2eb893680bb022403580670475001e003808900d6019c11d805d00da01ac06c405d80ba02ca003c0b3011201ac0348067000e0d6418b88fd047601741ac819a800f18bc044806d00d601a400388fd062e1b7c07381a70dc24c820d3c0b322ba2512073c0b300d6019c04480e680bb17f402e4007816602240358067000e039e2fe823b00bb24dc10588d2800f0bc449383f90112212406680cb00da01ac034806700ba07241c286e1047a19b414a821720ca416c8278f2f1b66069c24480e7000d0a560358fca839302240cdc06b00d257ca059c941011221543644089811202cc493806d00d2019c91283230852250443088fd0752352486a88191c361e3449b850b07a224ba044c19b0fca02cc03384b30d8e2504352808909461c7a0cdc0b3124e066c49e806709a60222059c927244a15244a08861125e02cc3df8821158902ce0598945114e0724498419b8166251414a858f0fca21840e0819a852b4dfc14a89270d82250430086a28d8315647f746a3816625144538931124e4dfc2a488610d86245c497881902321b0214ac9270af20a54853894089cb518c349930a852b1a9430086bd10321e342bc80b3128a249c453937f0a9224c449788610393228c0cdc89b06a6234a059c92700da01a4059819b0fca07242a8894110c20a542bc857d126213e499088fd2852242c97381c111350a56059819b0392249c2a88f3912810726368937f0af2515479c8854833702cc493854d124e4dfc2bc8f39244a2502059c93d0e261c5c493806d00d21f9491289410d4644c440c877b033615e42be893109f24b9c990890b016623f20cdc927127a48944a087e50d461c5c3928715226220843ef88190f1a1524430801f109201ac034805d229607ec2728359052a54c40cd81c924021c9c292834f12160d9c47e83210592234a393c92f10c2007473b891702320c4c28585e1077224da392c927099624ac25186a30e4a24bc89884e5103215e49bf8e77083a177c49b85fd2931)) (q (ReplayFast.packedGroup 6 0x904a8983ef09ce32542de87f884db021c2cc809d0572021c14180a30a661e4c5e486b706021a0c27c8439106215bc6498155085e09b4414862f237611e2180c005276d0ae6a9580a285070a0c9158c988507028c299908d03921c2a08dc6b70dce0de41bd87a8814714cc64787431919027604e94fb166902765ff8087023630145f5809d17ee028c5fe83011669028e2c49476813b2fe42fe83cc810f0cbc141832f28d60ce40438381166a11fc5a084e90a662d74532815b014616ec04e40a3838a2f1204ec2c50d5a1a2c3d8408786720cbc3578087013a20cc1c0835728ee001c9f184cd0b2a0ae433a86410146191a1c0d4fb065d0ce6197809d0a660d4c59a8b5909d251ac5908853058a501c088432f8a660ce41978c7086730ce41c3838088ff30ac63c81c515310e06299847f0d7e0e045b1447f985e320c0e28a9c870f14cc1c383530d7e2d8a1c3c35316b9098613090a505421b921c0c3530d7e30d455081c5190d0ce619c809d010e14cc1c08b5909d213349e083a908de10bca8c90ee87030d4c1c38381272232021c0c35307024e44550438798f62a741c0c15b09d220a49e087c1075215a42179032867330149c88bfe86030d4c0e28a828563056c451930f2a990276158809d050753ec5ab409d85620274a23830129f62d8429994fb16b2511c141835516822b1c9c2832706b62c82141c4e9288e13fc141832716410c061948b34813b0ac4043853307020c0404e8b6116825104563409d8a660c045ac8355013a30cc54f81bf143d0276299830101390a0e0ad8829070e46ec259409d88aa14cc23f815b09d2204441483870df61f048dd8579257a512c72d862f06b24f5c33383390506235c04e447f86aa2992180c351060230ac1a98a99037e2862180c4e909de1384619847f17920b141a98a9f02b61ec43be85bb060111fe19284e9102211fc3f48119262a07cc9a644e189d2204441487e90f8246ec270815b070e4af42bc842f2896396c317835927ae0cdc251868725aa1752270c4e906a6526c52b8a89075253bc86f84e089df3234617944115ed12cea6f954c8703300c5f58b3506a251045704347858a54a414842b1856231c4299832e823714cc08d8bfe856314cc35182b118fe423464042b1800a14cc351811b056213a435f8c99186a0d1c5b186b70dc60d4c2bc838715410d1e317880715f60d445b142b189d216ec15882c524590ac6a3c8bca8237300c8468c04810f046c04385330562317c5fb8c5d068e3194274838128d62efa1c0c2c5280d0d1e61389490d5e19040e7944b036a032c1508331068e31840e58a14868f001c41992bf21650cc6150825d0c7647da158c11b010e0cc46368c7110a631cc6148431142e0ac42c781cb18dd0ac6158944a8663046c04385330662214c1a385f30702139c344946b18fa16f46158bc306b612cc2d184ef225a0df414d867089df31f431782910486010457a44b398561abc72d82ff03624dcc376438187720e04a358bc2870316ec16286ad0e190d1e5fd838118010cc663d84e910a6322c2df83310f46512a198c4312859032e94280cb1321046e08d8c692722318a0aecd3502ba19ba180c6ad0ff1046e299811b18f631b464092e5105e1ee48978300823714cc08d85f3065f1afc63b42b18c5e09b2123c4312679057e00386410cde34d49e987950c4a49d434681ce8237046c043853318e2323c61784e902be322c21894b50d4a16fc8fd897482bf19044ad8d350cde0aac0ae95ef178d057600386b70e8249d4371411b97fe2fec2f98bf8810f046c043944706522d52043c11b010e511c1948b58810f0d1c197811b066214cc259838118ea30a41c0894b129e10c44148811102609b471687c10fe21bec3ef862f0c6a091ca6e944b02ba057c2bc856309de1d8463787fb03420eec15886ef010d0e0621883b909d20e043de87b70fee1f04a9994f10ac512ce1a3832f18e6529ca4d4347865e14cc6458c7b0862323441487f128190cc62998c0117fe2fe45fd8c0308620ee419883b908621f8ca78933c8237046c6348c6718ba318c303948082370cbc08d8c6d18e631c463b8431068d11e623c8336874b05740af9184868f31d496f940c82370cbc08d4331902209b43d6865d08bd046e19883b90912324c08d8c98866331ec6458c8f191a10c4436432f8a660cbc198834718ce31746318c270bf6317c0aa881100be1bec2bc944b0c5e535c3164347868e30a41a38c71065e0cc463a85fb18da0e940aa8533105201048dd8af30f621b044038bc10d1218bc2598740868f19ac1dc83470be619ae199833089670d6419b43a5874a2fda197c32f0c761a4c2598533184e318c63385fb0c4a18bc403862d8cd62bc2259c4b3065e139c299862d18da31d4638804115e630a4360c5fb0e1653bc22b84e08c5b18b4244862d0be631fa316c33309650e965ff83a517f112ce00286c1000a18b4259463b8d1e567c27592888c5b0cbc27394a50d450e961dc870b18050d1e3858c7e865f14cc197842f06620e9462f8c6718ba318c27485fb068e2bc461384e1900e53c4877434798c6319c1a883470e150e96a61844b074a13843168c7518e217ec0208af30a66189c3178807185118b6299862d18f631fc972900e8c5b17cc19944e1a986112c0168621225a010489043318662) (ReplayFast.packedGroup 6 0x1afc0d183468d030abc8e846158d3644d440c881b276e1a0435389fb17ae185453f48939992304c6218e9f161522466628ccd160e02c4607488f8bfa33b2446c54d2775222e1e890fe910717f452248818c0217f455b487ba5b64a3243cc4c509ae2156278885490ef0f442f3486d8d261a54346811710cb06cc0d886e690c3168c92540719ebe40d46d2903b1d7a157c038485d82e615d242ac54910961ad406b928f0b4614fa428c53f08261512426d3ff0bbd212eaf183e9255521261bb95e2908b55c4a86484187a60f041a3458b8b1617ca41ec02b09f654da41bc697059e54da051c2c50145205604b88148ee71a343b9477b8ef61e440cd48358356087a412c59125b91f3e3e78dcb1b8a101c6ea481daaf636b4202904a902b047c000480faa7a1ea21f0d16907c1202e12193c10d0a1c02402d40518351dde2ee87768ee71a4c2c48773019d1ffe3a180d68ff3552c09847f18e9e19da3f2c601141d1f8e11f8303047103b606b82c101d91f662cc941a8f9713f43be47b986f219243a047b7a7d2179c27a84f70f534b0c106802e8f47042cac347958b8e172435f476f894216ca316c76f1a8a062c2ef86930d1a18b23c6c5c52ab10a5e59c835f1691096e12d82971d511e1632191148efb1ae47c247778a1a1a623b7c18b0bce17843adc3dd09c11d5e0c58755805e13843a9c3c70bbd0cbe2f383c7065d03fe2e380fe8e9f134426080d68e9b4494aa546618d6e0dec33047438be61bb239fd45f099a499c3fe415d8c82057239cc5810e6e1cae2f980d709a219da394d1252ab11c9e2d291c9092619ba392c3c10701016e02d954e8e4713c42a2471f8a12126438a453989f214e238bc5cd0c4d097612e86288e2b13cc28141b7829206da389c0bf01861692386c4c509ae035a37fc37901ad0dbe1b7837101ad1afe09686be861311bc18484728877481c078843a8dd71c8c37546efabae145a376c4d90ced1bae1f192948c5b18b428d448d80b253320bec4f30919041e083817c8d7f049c017448d88c2495a1deca8f155a072c4dd436d843607f411d4289855e55aa0e1c107026106ee1b383bd0afa056c1b64095992a501457d40678d7e06ec643806b191e1a7464e8c35180a2f2c1b386ab012a20a48da8c81237615e403382be83771afc5b186bf191e01ac64e8c35180a2f2c4b1896706a62a842d3869d06ce1aac13a820f2bf246d40dd81c30512123482446c18a8e4a5235fd38900d64ca45e64561855e158217ac005207909f613e8bb104fa0bd45f5427d84fa0d6c4408bcc8d134e9c12f432185a206cc0d784a706410cc634e8e848197190406581ce82d30d6c05141378d5e06ac33b84d1026d01ae035868913b901ae198806b0d1205a450346a3837e30d2344c68900d61a8c0e08c2c8d4706fc344468b8d6a4b3a344c06b06622d040e58b5a85731b8c15c866e866301ac1a9877681970cc40654687ab7a1b92341c24b0a2d137e2d984df05fd19ae2d080d68cc31654373465fab66578c0bf4647a1d245b4375400d85fe0034373463b8362151207ac23b01ea08da276c23b09da08da07ac0f500fd01aea12806a88c70a742314635846e247411d408781e202b2035c08700d62d02003c0070cbd0e26003838887db001c1f64273800e09ca133c00704cd0bde00382f685f7001c17d462d800e1bfa030c00700c114ee003853a8c0f001c33045f3800e483a1f5c00707d5086600382188407001c101435d800e0d72149c00705250e76003839c849f001c12741a5800e06922b1c007233113fe003891089df001c99b4137800e04da270c00725dd135600388a0897f001c7c144b3800e3912242c0072be911fe003959288f3001c9d643e9800e191a0d4c00703510f360038e4c870f001cae44381800e555a1a3c0072ae90ce600384be866f001cab44335800e53fa199c00729750cbe0039302864b001c95f4301800e1f2a15cc00724e90a0e003910681af001c06b426d800e1352017c007005d092e00390d28483163ca3b4087810e01ac53281bf13b901ae1a5806a8343047c4ee41898b9653b2074c3b91429027655081bf1441021e1a7806a80eb1624985406b813a01d404384f90b3251ac0354075810e0674043807501d213e435a8599255e55b499f8188833b166435a876f0f3d0626ae182fe8237001c35b86e706f64382074c00727be162427c86b50496438204ec177010d01d603a809d010e166421c942f2c163d9432940a384860a4204ec075010e14cc051809d18ea0f64a92882f0fce03a41f493c116c20464a0b832503e64c52074c59909f201ac0c4409d810e166403a952510f214cc04e80750146549441491bb105e44bc3f3913510061f6472d83590236309c4928c2d0772068447193c10a161fec074819d0d12505c2428f9f0669046e043809d00ea028c2998e5b06b24e1431688292376396c1ac83b92782139c344939d066d028e1998075813a021c29980a3050609b461a8075190e2d8c0e28353154101d663b858900ea2a84414824123761a8434186e706b20cdc0c1819480eb001c2c48969023630d45e5835b06aa2bec03a82b9192901d62c48445034e4c2c2b980750d1e4d6437342b98b7a090c1a34241800e162461a8969105e20a48dd824117961adc06786e705520dec25f865084830b143d890cf02aa))) (q (q (ReplayFast.packedGroup 6 0x438c361446388c6261432b489391262f5a48dc69d123521ae435840d28c23762457cc8d115e2f1ca908c2e895b32e466584ad194520863b5882d04fa261c3a547bd800a17040ed90a08e13001438446bd8ed622f4416860b076e142c3de87bf0fd2208497986bc937b26f44df8cc0910748ac45e88829203240466249d5983a33ac628954319dd27464e8907517c1274683a8f2517b9273e34e882f0fce01a42fd8cab139e0ee493e49cfabfa332a4a9c2cd053120b64168bb306be0d8c5d4491b8d3e340448d8cbc87b3076c1ef89cf0e1e254c83894f70bf60f624e7c69d139320bc3f394fc91b71a7c46d8d06853308fc14c823a910730745ef8ce9058a220a4afc3ad129220bc3f38d4112bd271e0c589811339175e2eb8be7276d26fe1d983b7195926f61da83b7194526ee4678243124102565e58c9d18ee025460249b9a80a33a2441cc1d27522c5242dd0cb12691f9642d87e5149a573c52347e58d4a220c9db93850fc9220e52788831e2d216e4e889cf23662752300d22b03b6216a01ac601006926d63b590e5117926ce01b820f142526ae2dd85fb13011bf637e89c08daf07040df8c4c8cbb48ac01a94e1107656742bc85450d421b5c32e877e912f011445e85fd112e047c0ca49a78d3a0dc22e9c5d306e11c4e4d185a50e2603544bb49a381a202fc4bb49238d26359412545fd8ed617f445e491986fe40f4034876a83770dfc70f81ba92070fec83748ff88020ff4835488981a225e41ea4875a0da36f4205908690e3076c42fd22b117a216e2e0903e909f09bc11e41bb9d06032406285a5037616d448188ff12324ec449141bb90b621d4444885f109e06ec43849a19d06022c0468d29006e3894427499fa456280c4fc82c5245600dc4e98a03148e292c34e93a8933326643b5499b837e30ea4ccc987221d265e13e876b130e01a24c7d22b1317270452081c5142126262a58066911f500c2ad42cb85960d1c122888e930f17fc3b5498581860b0c1ea49818d3a46c212ec3f728764cfc06a825c92ff55dc312497d805625ee2248e6c92f3034405f82c292ef0b0cb0249759a3e08d2325c6b50c96543a447c69508860d1a300c601111d25c612c800292df33645f48ccf15820ac4612496d9aca0bda4b5c5cb125a444432b4443888618aa4b3c2c512cb090c31e829092c71a7434f8cbe888f111c9584961875a547a4afccd719ea568c67147d1996633ac3e88cca92bb0ee4665495b9fc633ba4accdb302a23cba4a4c94919dd255e58c8cf118462f94665940519e925561cf854092a7322c64991b3192d25466048bcf19522c04a028cae8247048c7914805900a2c4a4a7cbd9182e336c58793f119bd20164028bdc9217242c649480599da32fc4028ce68dd7151c36092030dd525362a386c1072a1baa4a5d3cd01b1252655c8cd3183a09d45ef40a999e62f8c7ac80a891fb23f45f141598eb21512019c03302b1245685e89152031251e2af8de0928b054c0a88e80898319dc33884d109820aa491787c901ad25063b0849510f524fe37b947507fe24f67138e8b000124ee99f943b2619117688a84b888b7116c22e8ed288d71aac235493988de4cfc378493780560f9249acc9918d212b46434933829a3532498ca1f142a12b450d47638ec628fc2558a26925f4e5c22548fd99e633a455e8c2119aa1a7413a470f8e1e23f23b1c4a9096228aa38ec7630e3a35ea001c0030c4d24b6313862901220362495cde902a23d1a494c0570ff1247e02b83e48ec717b43b140a9957a331c61080a919a9245630990c6921b00ac00d81308f9f32144868a9e8e1f1c3c48a46f18f9e1bc240ec81d123d11ae319846a924f41748288613200124961eb84da923f36cc82d8403209d246e60682431609245e5548a33038232e248ac63d1935244e1218b08922312a465947658b7a1d92486cc0319362f240dd8c7e9217326c63a8bc91806501457c4901a366332245fc5c1117d1a167ac8cf28bab1a7c40893c10fd21a142ea48fd9e86325a47dc11f11eb17ec3e8c5bb0fa123c62f986768f6f0f443db48ef89c223b619b9420832b06549db48eb854e1b92473c2cf059a17941e383db005d10ee21d828291cb070457548e3837e0ef246ec55b2a6d236e64f84ad196d07760ee931311b304a409284e091af4b0c26693e31f161ff4903945f0ea6477c160849b005e035c06f845291ab2f545d4954317ad234e892921a919b1d3409848cb8ec221ec24a92e0853f2ba461f829f17d922fe0ed9062916f163c1094297852e2e4a41bc691106e0fc41a3466b8b4619aa0d0c1a114c90f0e10583c285330a6410f48b58e1a19da3d9c7b306911e561eb85e68ebb4c4c482879503b90ef654981cb15610dc61de92151d6a311a1b6c75d26f50c861b8832083f30c8c1b640e181c207e21aec02506b91e8e28887a29167133423b475d8d6a1d72457c06b19211d4e2e38752875b1a6c1d6467989ea54520cac67903291c661d987188a7713e429d4159880605621b2c2ab06c90d7600c835c914f13e42814607920a181a23fd60d08fd228e02791be914341dc6e083ff20dd1c7e38a844d01a604e438f489fa406227602b83e691370edc1da8a2489ef1a5c27b84f5066a0bba44bc82d1766072c4554891877e0f3c127481b91222f5223dc0c708f51a9e34b9515059a) (ReplayFast.packedGroup 6 0xf6687f834b06a612dc02e83d905ea176a1ecc00321fe12dc02e8123875a0d2c1bf835305ea048c03d841b084648ac89a81b91076275409d81f303fa257c3b682671232197481b413b82760bba091c34b06a60d4417a837f07b207cc2ec81230eda48ac3bf896112dd17661d687e487b30d441a583d880bb017428d81fd0412248a25bc34b21fe04642ec8195096e176e1bf90388bb3265400144b785da000c87f834b06a20d4c2a484b68a6f187c0ac4195905a17f40ca88bc896f0d8425b813100f60a6225bc2f506c20eb4082810b053201f420d89f7226a20ec91580a30d1a15142bc959d0f8d028e05186271a3e08da17ac897006d0b0e2e6861e843348ac58d922b19e6309462d8e9f17d1028eae082c28007000c9fb82f50696086413e835100ce082c25b922b192a1c3c57d8bcb180a16fc05142f580064fdc17a43d985de1a54166815885eb0d2c10c90ff00cd0866001834b0432082c17a93f70bb10bd629b821905c20824105800306960d441fa83d927ee07cc1bf82f5000a176a1ecd26107b20f7a2edc8ff0bb622822ecc1db24560dfc4a545378006176410cc00327ee0d2c1bf821910e212de96884b706a20d2c1ef813b05de110c48f40d581aa1fb422e44b780060d4409d82ef025a14cc07a829908c6433438b421986960dfc1a88219096e48ac0ed85c1117a342483887090bca38a434a85c704be0bbc80288d52afa0ecc29b9079171230ec659952117a114de1ff83fb1b86420c3a39088896f08641a8834b13d2001409d82ef07ea12da09dc35106961a541668971018257044fb813b046d12de1bf81190d7a23fc4508747210d08661a5837f06a201740968127096e48ac29b81db117a086438444b780ba049c096835101ea433449684b700fe118a2edc0f72725176617693e48baf56dc29385088a6f48ac06380c90ca914ce28989f280bb0174177433d89ee146a17ac76b117a182c2eb42cb9c4a1d22151c8dd047d0a7e55c8c51037e291a001c34b06fe0d441a9800303e607f410582a304be0b2c8a982f512360dc419e85d9053d0cf617a8811053e1fa41db8d4112150b2e1a8800304160a8c1a581fd04be48ac0f9837f00ce22f4165891b12ae26e44088609067a1fa49f0881a85970d44001820b05460d2c0fe82cb279a082417681f306a60e2412583a90a66145a19ec69d221e0cf429b453384be14cc91588bd06fe1db43c5898e8a6748ac45e837f11fa0cf434e8d01087f30741218b14867b4e3444142a38596000c170820904160d441a9834b05460cf493083d987ca1a34122433d83e60cf429988af10221fa41ec941500de1f6a1eccd410f9d0cf60f982f507ea0dfc47f806f087e030407c80f707a90bd613e876b105a0edc4cc42a38696000c0fe820904160bb40f982a307520cf48a982f4867b454c2ed42cb8006082c0fe81f306960dfc1a884db0596097c0ed8997067a0f7c43483d9100a22bc4a78893096225441d9906a867b0d2c00181f304160b2c4cb81db24560dfc8a9870885970d44001820b09b608240fe82ed06960dfc03c82a310420fd4a018a008547248c28d407987c655241e685cb12d5000e15193cd00060bbc34a88e700f2000c17782a3279a1a9c0ed8691069648ac1bf88210d921c2203cc00305de0b3434a82a3279a0d441a9834b059601e40acc97712e2189cae0897480f3469c0268079087d02561bf89fe80070b8c151835106a60d2c001809515b21ac419e890d06c205642e786990ff213e445141598e2624345c483610976199c0ac4713a34e226423b415993461c4c0ac4667a79a1a4c1498971009e030421f409580060d2c1bf835112c648ac0ed85c112ae22f404a8d09105244d486c88030c064e643338c5b055e2c6a4b1c00325a204641a5837f00ce001435e855b210d000e151834b06fe1d748a9812d024e03d486680032456076c4a5c8bd0e11000e4a5892d054e000a21fc43f08ed24d6304874b122d2376a2482c301f211da46dc5cf115921a634e88db12c5187e06c861f011e24b2151d40306960dfc434834b06a224d417786950d221a5c15182cf059a0fd446e84db0a2e146c50383cd07ba26241bf851b079a01344fe85b50ec60042503c51b079a00dc0268d2913fb56dc945814b01a6411249ac34b06fe27f4434d22b117a48ac26d81db0b8234248418829126a432c86c8c5919ea21a45f24a0180ce0f7c47f43f5a67e09741d083f5097127f64fe834b25a20bd206ac0d50186000c16181e704690bd61bf82f493ff156c81c49fd82320d441a9834b04fa1cb445e860525a21af4096812701ea02bc866892d001e12dc36149139226302a4fbc6c31a7e08da4bbc4b70d8625dc153823493e722642db47499b4a3c8c3a48e528cab19544f949f589f63f624f9c08f06fe26944678921135a26a445e9352922730ec5e88b031d3e32c2480d08b20f210146e148d5998e244c6084893981a330c65e93531609206e1db8cc6853f240440891350d9e1fdc41d8783053e206c44994d911a927c60f98980920717b42f58fce91ff240c47f9069080e41ca481d077120642024f4c20b01c926e660e8cef17be2c544dc8cc08887172c122c245088526fe60c8c4f06b62f6a4b5c4b901aa25c230fc1db01b2187c063896a930b172c4bf45db8bfa176a361c29d0585176e3b588bd0bb6)) (q (ReplayFast.packedGroup 6 0x4ee99f92530c49037e58a80df18a22f7c1b18cee8127024c0a787f481bf33ac9c28c5081bb308c55f8be5149a332c1588cd6812b2ae40df8c5080e31a8c5504067928a24cc69b4053837e3162022d5c50ce100fe99f825d005a2612004c13b1141000e001835106a6002404a80a900e200fc2659243079e0efc33782c10106024424d83470be60bbc19a822f244a132c337849b23ca1874048862f05560d2c1a983cb008a0f2c1d6814509fa34a444886a122ae26ca01fd40301be000c00480a900e202541a8835301ba133401f91a7009b01343b48472807f000c00480a900e203741a5835101be02541a984cd27c6169c033803f06fe085ca3b85270b1a16442c285f302f619d41658053014e0f94ab8839b0489037ea01800927ca03761a58003001202a4033809507520d4c034815903e60dc42ff910f06e102a610585e10d2a0bba038c071244a000c038931d01be0eb404a91c500060d441a580a9101a0374337802d072e261431784b681530d4c04a800900060d2c1bf8351134205640fe82e1066a13bc27f8399130a0da4054415992a60bba06fc07100125442038c095000601a403883df299e082c14c40718006025403480df04fe498caa4829905c213fc358800301be00249f2807081bf082c40b80de80e30d4c1a58003012a01a40dd92632a92002427b851702b20d4404a800306960dfc14c8071041213bc4cf80d912fd05661a58123a45622f2051c4ff05dd01c63c595b70a4e175c0a580d3222a01c204ac00306a20d4c09180a3244a0252051c4cb248611dc16091a704f2029c00c8298812b025487f83530696028c1bf80452071028e1a9834b06a2002400190ff024602540ac854d008a0dfc051841b084619dca7c8229207a2ad41b840a386fe0114818922b01450566a2980ab0159028e1bf80a30b6a262a051c37f075a56dc3b68e251292245c1dc8aa6808b01144168037023e065204ac12301460252091d0ff2806048a09ed393045e1bb209dc13b1b6a1014834413b88160ff46db40e9942e03a450e412386960d4c1a88003012a048c033813b099a11dc8d389388277019c01f837f027640c430289bc8277019c01f837f20de019c30a89bc807f261c416876b076e00fa091c37f111e056204ac00906960dfc1a9833d2456023404588bd1c4a22c2004c35305da002402b8095024621dc2f092c302620a9414c8105082a527a091c35300120bb404a812306960dfc09d8361054a0a6409e815985ea40e209dc009012a048c1d4834b06fe144c4649038812b002402b82ed00060d4c06f80d50a261b341a9800900060bb402b80df01aa0254299800305da002402b80df012a144c10b92630531037e96180ab00fe0a6204ac00906a6025406ac90d123d0256004805705da000c06a80090a22144c1a5806700ae0bb4001837f06a20d4c0558299047e13b4053802d24c643348a881eb2c261a84327831108ce189c38a922b117a269c48086cf0f0608648da863d0d0900fe45e803f0ed500260018095263a0bb4001800900920356055807e80130bb41a980090bb102561a9800906c2243417680030bce0d2c1a88095053201ec2bf81c3026203542e7954b244a02a6350922b05ea0eb43e384b7236a15e431e82bf0151035614c85e7244a008c06a813b098a132c20c949f0f9a25fc38680df089504ee17a83ad0cde18bc915882921b24e643e340d585ea0eb4211866f0c5e45644e14095911e1b3404a4009932a48ac00182ed015604b42f382e3069603d403f829922a607ac1bf8067117a21d400488ad0b6a22842ff8a468147155c3664095a45622f404a4069809a2034a2d807e8007000c1a5837f0146440c43880030146440c1a5801f00d215340f989b50bb501a6001801f01aa0d4c03480a30276015c486836107ce0a949fa40d58006028c881834b06fe21c4034800307a6028c06a82ed03fa248c45440d580d2000c1e983cb014604f41a8834b0276049c16180d50a6d04f6210880d0b6d028e00193fd0145048e366855706a60bb41b082a481470d2c1bf8351014648ac0ed85c1117a342425b40a3827a0d2c1bf8353003e0bd481c80a30006007c09e81228147000c03482ed027a0d4c1b082a50696007c486805707ce12ec098810b020a0b8c1a8815900fa028a0acc9a302b21a34a7a42a588420a62051c415293e028a09ec0690752000c1a5837f07a2232430080032a220d2c1a9835100d2000c1e583d305da049c2898511054a0ea41e888c9134e0f4c09e84150a8615042bc86a1236a270a09ec5370b9a04f2152d5b71d061d64945850901b2034c22e406980064ff403440a381460bbc1b089f6827b118c3138d1f109e08ea034c06903b60d2c1bf885e80d30f6400190ff06960d441a984b903e60bb402e89b5054a469c09e854d0b6e10641d691351076130c2a185790b0a567401a806889870eb41bf95b71c4a39cc4e7806911022522152c34b06a60d4400183d909720bb42a682e106fe222421485b107e2268429a852f0b0a0a9419a4069875a44d441d806913a2252225cc13b07b2000c1a5835106a617f48d3807d027a12e41b0857f0a9a16dc20c89f7293e028a25cc5530a2a4d0434984f50b6e130c15984b88bfb0f641a986c10bb30d8414c43d986960dfc1ec8870896f48ac45e91350d9e20ec3c193990431) (q (ReplayFast.packedGroup 6 0x6c42c786b504164b4433385e1116e1a4c1b685448dbb443493e43119cf63fc215bc21f056e23aa102c15f040a0c4434689908daf047c000864f012e266a10cc3ad149a28b45198219148d1af65768a951876205462040afa8a6021c8d380ad015e08e40608019043d1a9e5768a95187631145fa815b012e38ba352c69d0d9e20443c187e90f86244a06fcc5901be3142298c6b50a62185416788d28c2b4a2c30a46a389e21ad490d851b24c6480c2e7468786fa1a1a342ca03149a274c4fc8a110e8a292a333c87b251a163c069924e8c0318040e1465d96062c2447a8b1483874e140e1425d98a209746204053957e014c526460185c6180232ac8b1110a06fc4a1464f83862bb2313c807152a284461d88fb188114c627e85310c2b471c373460b82f606b4302c1af0dcd1806501835b13f1070e0e189d2852700bc14981050a7d0a6602482988bfb167cab645dba4f21b8a2ecc7631261013e8df804f00de029c23780c3217116d6349877d1196156a2d3c3c90d7d0a2e146828b1fa5158604c8e948aa707e401741c78d720b24017821b0632071c18e453ba62a1ca419a43cb825a049c1e545378cc20fa2058c2c10161071e0a481c68a671ae498e86ea8a2308741109155092d13de1f888da89eb507c9c088a689db11ec13383ea862f0bb42678221240e0d4c10e8209059207f44b68693062e19dc01f888f2b8611743a781b3293d0c5e265820903fa0b241a986770cde11741608221048a06940a186df062e1b7408b44cf841207f416486b912da0c7418c85cb028e11ec19a44c585920cd43868147022e06b498f43e3834a189a1e6c3e32a920f344c244c38d720b241a9834b262a0d841298235099e130c1b086b9098a024430e82f712522da2267c21d0c4e18a433784d1099613342b1803f111e0524a4f44c588e611bca24804f24864982261c4cb0977226422444b980b64c7c0a481470262005405581a480b7071cae6805a856718a4159866e873b563c4bf86270c86577a129c2c906a60c748f3839c83e34c54093812d01b20b241a9834b09e625f435f821b03e2094c1f58826896f109c114867688bb009c04880bb0142020c26583e4848b0364122802e8893002c11f42359a3e4484add8235062d0fae88c95cd0ae10b0e017844907d508de093812d05920b0ca10403989e2145c093812d05920d2ca10851505860e6c2e7821b007208da1cec2c906324c541a591d508b900e64bc95c523aa00e40f8410b8d6e0de410e831880c3008c00b810b028e1df41ce931f00c25732231c1fd04ce25ec19a445d863a08d62bf82348843036401794330c4a18ac326825888371a6428d839b0b9d0ee61dc955887b31c4c15143cb877e173c01786990a22028210bc1cb042d0e2627b83890d32449405143c5a62a04b435b835305920efc35f821b24e603d21dfc3c5286601ca1dcd5110f010e2e06c942086d318dca6b43118c8234d433795bb005a0aca17cc79f0a920672065c6410d6a1d7c06542058c82032e06586e2834f19049e9873710c217cc69a40758b12069c03a8205291d097e3208760817b223405e4217837e296201ac35100060ca41a58035042e082c968922b117a17842dc92c30bce0dfc12f835306d21cfca05838b05f22c6c560957d196a025c71f42f987720be418881c3058a06fc4b28abc8773280c4e989f914960b141218d0127510e2e91588bd15da31545dd8c5b12ce2fd21b4c00306520cf691582f58376263a171c1cb037e2aca13ac2431495085e001834b042e0ca445e93910ed5085e1a882e304ea085c1a98003065229440df8ac0842f0d4c17a827500060ca41718217062306fc53e421785ea09d4001834b05c60ca417c81bf14b6085c55c42f9837e2a1217ac00306520b8c1a58275140627e4523821713a50b8e1a8835304ea0d2c17182f513f606fc53f42f585ea0be418881bf14ba504c87288190ef6208a188c1bf15750be63c98a4885eb28140df8a8685c700d413a86a50d361ebca1a915684eb0d4c171800306522a54628834b17ea316c5dd869d04ea311416286ab0d3a1b3c8da94010f0615e4273885885c74ca4629879317790b2e4df88ab1175085e2dd869d0d5644d436791570eea1e3c3c182f90336085a13fc4451e7a14ea10bc5ed130106ee36b87d503962aca0cbcce9195a33bc7f98cd2816355c40cb409da7b6142c1dc8ca4806b000c194922b006a293462c81bf06a62afa01ac27f006a000c194834b013a222c1a882172456170445e80b103760abca2b8f24813b0d4c04e41bb95b62c24355869f22ad0276001832904fe0d2c1a8922b117a085c0588f2510861e4404e838b0c060abc0dd40b1a45631545dd80b10c661aac719427f803e00d20ddca5b0c6e06ea13cd4a90f1d06ee0dd81bf13f106ee6d3883f037e1beca6b89d281bf31542678aec806b000c194834b006a0d440dd8ceb19ea1a7406f41bb917a09e467781bb163509e606f869d13aa307458a8c510ac2210a01ac00306524ca4352803481bf22f406f9135105e1b3c35487750f1e20ec3f3878322ae3c9458c8c5917ca308c17c819b0bda4d3201ac035276d097661d82198772403a058d22b18aa2eec57680b117e9085e9158b1b184a33d462d8be92afa1cca0e1c1bf14b506eea848c5a832b0f0435f414f82a23cd206ac51301a9) (ReplayFast.packedGroup 6 0x211428894f9063a0c640a4922f23aa19c206cd22b012a01ec0019315041608240fe81f3013a00e416484cf12da087411282210d2616e42e580d90cee271c26240d98c3e08640a38d288163000c1768252813b025403d800328d648ac03d819500720f7c0c480ed0f7a02ac04a800306a20b7c35c82c9075a036408c8361121a173c0ad81f304a60874ac784df0162065c26380d7102605243df931f013a0d649d541978b6e14742d940ed81b20bb403d809500060d4435c8039032a03640ac890d06c20b241298235056612ec1b0890d046a03b4349821d09710566915809500060d441d6818902b2001489a881103e620ec3f4825313aa51c403c40d9812a01ec001946b012a01ec0019315041207f408a8039032a0f7c164922b0312065c4b6813f01b2062c2b588b0832b025403d80030d7200e410582c905de1c6c87f40df8d3e23546814039812a01ec001922b01be15248a18655132a1524445800309e2145c096812706a206541e081fd0072071c20f81f881bf02548a981c3012a01ec00186b906a20b2491582df04ba037c29982f48527000c0e388990aa5037e06f86eb0df5097627884ad2b1d0726164931503fa082c10483888387025403d80030d720b24915801f00ba1baca108127025a16e42e585cd01b250f488880c50316169467d837112d2186c3ea419783e6056c0c4c9bd0391056e12e80ab8156065a0acc3ad226a204441d87e913aa1b746a085f881f703ec31494450b6503ee3b7865681db24bc4bf40cb8d3a48f2055c8d119dd01e610d821d12e1017604a800306a2007c98a81fd041201741e6807880f70d440bb818901961cdca7d809524560b7c03d82c9021616042f988b5031248ac06594fb05be0a4c07d815b00d61bec300407b80f602ac0c4922b019653ec16f82930d6a0254466836104120a6203dd22b0312032ca7d80ab05be0a4c0ad8737012a01ec164810b0b024c542f981f3116a0eb44e4806a80f7062491580cb29f60b7c1498737089e02542d3806b0d6a01ec1048159106e03b419a839f1079056617081fd0d6a03b405184f7066a53e427d81ab09ae1c34335863b109501ee17781590d2a0b34167807b005e20dc15283a681f70624a7d922b0156032c16f82930e6e02543b080fb03861ad446683610412012415b823a81f7062491580cb29f60b7c3b0873701f6070e33087430a6d03ee0c4922b019653ec16f8293015622dc03589bd07be4a3435a860b23fa070c05f80ad127902ae0c4922b019653ec16f82930e6e02542ed95e701560b2408585810be6035c313806b10f201f407d462781560b24a1085b9284a48ac0c494fb01960b7c149815b0c0217fc30d46018c0230ea30dc69d10221fa47f38ca7038a2a9a055d22b0bb60624a7d80cb024e0b7c149815b09e21ad404a86a500d61524a9b83f1066a1cdc05581ab10a918066228c55189a10c46f545db89e2062491580cb29f60b7c14986b5012a176c164841ba62a07f420d45db831248ac06594fb05be0a4ca88806b0b4f1a940ad42938e6e1ad404a820b015243fc2f08057073602ac0d592c30d2a19ac42580d70b4e4a64149837b0549062604a94472456062417a44df8df62a5461d8c4d1882119461a44ad8416171c2e486bf262908161d6877f040a44d440985fb10061efc04e865d095a43420c4c58f031225042d94189911a48ac04a93f709be007ca1283ad0592062432587610c5e163c00283f71eda14c419a82ef02321f4414f86270cb9137e446858f0d6a137a0e7c6410bb6073a2fcc95d196514fe65585fb12b9056e6568ce9183a2ae4669843f02b6186a21fc43f19d114c64c18973133a12244d44519896212ac55143298c561894326939485c71c7ca19871485bf26944588921119e25cc460898c84bb1a7436e409586a20252102ccd30bf2330204ac34b012903b627e88d2815f0eb412e8c58812b0d4c04a8323065248ac05780ed05d2081437e82e3040b1af450841eb8c021dfa076c0ed064602bc04a8329245600d435a84f105f21a1439b82050d1214c428c82eb05be049c096864f0caa486c3538549293e14fc4aa85a3005e17cc0f5823900fa10641f486728d4f13c490d837100d6195439b86b506da1c8c2d185f30d4717fc0074519864600d434280ed05f2081429886b5012a0ca491586a3059a0adc35385490a321b7c42046a785f20dc435a860b015e01ac37d85ff0d4d1bee171898a8d4754443514685865248ac19180ed012a06ee1b8869d00a7014c30087d481db0ba404a81bb0df60c8c01a86b525860adc10585e10356179c194922b02ee182c0768e830dbd03b634987370d6a03b430a81a90ab6170a076c86d01da44720ddd22b0652082c9688095064606ec34246fb864600d4194922b09e2195437d82df024e04b4270921a8df7082c2f383dd064600d417c84f10d6a0ca491582dd258617843059317056e1b5c30a84e10dbf34f445889211c22241a36bc86d022e1b0e29382fe812b0d4c1918035251a1b7c9158329284a47f40d68e73015e025410288b700d60f7c4de81c305d224f20e1ca7d150a2aa45558abd15721ab416284e90ec9025619180af24560ca401a928d0dbe50941d691fd017e1d8415483590d8608640e182eb06c2193c029809504b217ec00741c38d7a070c55f86d719951b7e01a928d23fa))))) (q (q (q (ReplayFast.packedGroup 6 0x9401385ce80e70dec37f40618b5a0ce41bc86e680bb28e42188a2c80a730ec62a84311889013e0f2929e807f4e9c13040398b7e122a01ac0f909b9000e01c803528d6000a01cd4fb00070d2c00140058c621c02001c353000600e401a835105920014027805300ba01840fe82090e52117401f4061806a1ae4164832300064c54129821b09ea2334486807c80bb00d4164832306a2000c10583c30bc23e2c46b80a90b8e1724098888f00c1014e01c80350d72013c002832306a2000c02983170985013e0028039009e01740968127000600d435c807506a249cc164832307960efc012829280bb013c0968127000600e401a8075000a0b24191922b071602ac9f189ad1242250c4ce898d13261aa41af867e809f13c40018039006a1ae493982c9064648ac98a809d291201e40fe84cf077204540518221011611ec458894310ce06e2002c039006a017435c800500e6013c10582091199013e0398005007200d435c805d0006243402788cd015e01f602b88a2809f00e403980350646001435c8253043a48ac1a8805d059203ac2e081db01be000c02784f927960fac98f8105065d013e37c890d009e015c04a404f921a046435c81310ff20414027931f07520d6428593aa80e700e4915805d0b8200d4164832306a2000c98a81fd04160824394803f0316233c4ce89a9246e2692002c05d007200d41a8832305921ae4075922b0b82076c001927309e201d4002901b284210fc2dc807913e204b4001807505920c8c1a8807301e901e6001807505920c8c20d407584161d7202ec039006a0b24191835100061ae402e82370162087403c869300fa082403a407d807200d41a880030646017435c8237016201e4349821d059201d402b8049054501d61b0890d0d7204c40308105063656041c181b5014e553c1fa8413082e11da02ec0350d720b24191931500ba07f4104896d0d26187c09f817b02861f2429e407384360f2a01cc0390006090419e405b8d6a06ac0e7403986a200e201fc2f7005e09149c0839b00e500e601c8003007e01d402d807d0872160c9e580af0a7501f602d8075007e1adc1648003245601f40f981fd04120334465860b27d60914176813f05ed01f6915805b00ea0eb401c803f0592042c35b8003262a041c48680d50efe0a7c80783a90142237406c807d1146233203ec10b0c96037403e823e81bb035c335837b036d036649a806a81ab042c2c785b10a9a03541ec405ba45601d401f82c9000649cca12805b284200140f985b91302337203ac03f0d6e00e4001820b07861d74029931502ee243403a8095809e179203ac90d0d6e0f6c49485b50261016e915803f0072000c32a83c4807f00e4915805b012a00fc0f98075019b0eb43bf9609053d01d694693bb23fa153403a403f812a48ac01c805b007e1d8494693bb23fa02fc4449217003227da04ad22b00b650940dd407ba2a20ada03ac0bf2726222202dc0032456082c1e1875d00b5014e105875d13d21714b0683c707b61fe41778695068e0f6c2f2403986a20b9c01c403f875a014a01cc0030072090491587d52456000c01c82410df500e603d8095075a0c8c915805300f602541d68323000648ac3338761251a4eec03a864d06b20df40d6854d00720ba406e9385000a2a545fa8c45007e06f204ac07b0646000c91592730d6a509417c84f106e21a7402987370c160b7417486990cf2522498b81a306da1b5c30a85450b4602542e7802522a217cc034c069047102569e985cd084101ee001875d07860c8c91586b500b64b442f090ff0e6e235c0d586930b9217dc034855b2a6e15046888023028a17ca02dc07b2776016c3ea407b8ab64b44333405b83d61a7c48b403f952a284408f8c4080732b6c5718a5b16122bb44e98b0d06b60ac200fc0bb00fd000e1a9834b012a01ec0018039007e027416484f90d72229ca19805b003e02ac44e80b1043a0fac98f92ad0eda15fc15f85350851016e281844d29aa034c09c8570807f00e404a807b00060b2401f86b300b60274058821d09f2450c1f5876d263d02ae00184f31c3e25f4093833503e100fe01c809500f6000c02d809d007e02ac057c2c906c213d2055c0030592507c27c86b90416094c10e94e907d64ab498f403f812a01ec001835100720274915805b09f21ae400f815909be00fc73987050271027600182c9283e13e498a81fd0416017439493811cd9017600193cb262a08240fe86b90592133c066821d028e13b498f405b812a01ec00186b900720b2470f805d024e04b402d82e280bb0254001805d0391016e70f800308c607c201cc09500f6000c04e86cb012a01ec00186b9007202ac058821d06c2016c06c890d0b9e2274915835105be0274ac780ef05ea15342d885910a5e09b4212405b81560bb404a807b00060d4435c8039015602c468f890d06c20b2406c889f0232027491580af073a0acc349805b089215fc3a38419293d016e10e86b9096e19dc02d8229063614ac21640af9a3e08742988079015e1a4c102854d01f6074c13640d98156027401c809500f6000c35c82c906a248ac105801f04a60b7c2f092c321fe08740d485c7028e018498f84132b9a3db2055c0392456027404a807b00061ae41a882c9262a07cc0fe820b0412036416f80ab0e5214ec27f82f707e216e40ad89810a7e) (ReplayFast.packedGroup 6 0x4c2c2bc95d30fa627641adc34f06d50afe91289dc820f279413f91090396041c2a8827fa45627b2083c1cb2ba6204c3ef89e106d6156c4ee835b13be0de4083913f0af209fc4f1949b06aa15f41db89c513de279ca2583610c5e4efc4f5427f86d6072c40987df06b6277c083913f0af21b3c3c182bf02aa1ec4a3589d6820f215c25184070962526c4f589e323be09fc1aa866f02222714317810686f3204c3ef89dd06b6277c89a880310ae1d2c4f38355138a52e44f5836103fa44fc4f184a3285e14e48ef872a86c31ac436488130f7e215c2bc836113c6526c9ed857d075204644f785e7250e177c37394c90d261a5411684c109c10d8642b953d04150d6e1d994db0e3247bca4d84e7085e15e42b789e2805b00b400d821085232e5c148414f829e37021acc4e70ad104362df863d02190d4e0018b76858b08541538496819f162406782a90dcd043612182c502190d46047818b134a25cc9ea898d086a01042188225202d0c9645e8324868f3fa486185f521550cd67f585f121590c967e1903c85bf03140d782df005d0c8e25086e12b310c762ae84528637157487a43198cde0d04a2384a123c90c5e2a3813285bb041416e430d800604ca17cc55d22290bde51781c5136d0bbe357944b24f21b92176c2c5048616fc3bc943502d10116874804485d31ab41b186372955099e133955d005d06860d08b56838307043c342e7a4aa099a002c5bf00090b0e0ba82c285c73eec5b242e18006044216fc6930d2a045a16ec5132b0d0b3e4f385fb13d5072634e81c8852306dc5cc42738a1a0f92049c093013302642b0424f803256a20f2d2870545078e0018b60821b0d9c148401f802a007a06dc091000e424c06d84510896030c06981c681b7001c33b81e3021a036c16784592126024440782bd03ca080e001835683cb078c08680db059e11648498091258a1ea20f1c0070bc250ac337410d83ca17848498091021a078a0f2d0930d261714a6a857083c715c428087a8821b166c086417186660d22086c499012217ca06dc007012219dc337849b2856177c2f0911500b2036c2b685b281b7162c2b881ff04cd001e048848f26ce171494392d1000e44541cb80db09a6136443e87cd0a12158c0b887a881b74d9c94392d100b20e5c24791150b8a02441c38091091e4d9c2e292d1250e44541cb8059021a079406d928725a201642e281e283cb080c12741e383ca0ccc0f141e583fe09ca0f1c1e30a59036e0f29367250e10740868007091e036c88a410d83ca4d9c94392d1000e07fc208868f083a123c88a84ef0ae204342a141e5a6ce171494392d1091e445402c839701220e1c9b385c5250e4b44247911510fa13cc003850903ca1ac426e80f901ee094c169c00303f70cac1ea41e58d32079408984ee800f4a1c968805901220e5c2e282cf05ba0d0402184eb000e1494abc84bf049e3bf41ab40078b8a024416980070f9a0c92003c48f250e44542e282dd10fa4cbc16f839701224b4400386a1059e0d04169847f075215e433882ed05c218bc5b981fb16e10b86251842f0ce20bb4317845f0f561eb486c87dd0daa47bc5c942dfa50e0b7496882cf0682010c1d4842f05da01045b18a6516aa2b1c34d932a85bb0b4c2e280910f9a1c32169c48f250e166c88a42cf859e46bc3208499250e19bc33891150b3e11fa167d093089a535424d86e8859b0b342ef85c70b8a4a6c21342cda50e49b20e0c3bd0382238c62542758d5e149c13a8e5a8593078426582c905460f3c02884768593132c9a285c504b50ace321866e856350ec94b866e854b0d3c0c2c1e104b209bc0c295b8854707840018210853f07cc065429980062cba14ac00306550a4e06080bf06f909d60d886c282630054011813084c319b4259425d802e24da129c0c124f5091614d912c846f07040df8c2c846b125432b42298052005c108422593762692110c2a90ce1087654d85191561086e2be913927b5047616a811c8433151c05c42098d6e198441987b90ffd01869dd80610ca1076e96185c503b60822105d2c31f161d52104d2c325a21e34ac884ef250d08162df870083fb13a4a4d913f21de0ea486f41f990d642d20f8c69f16ad07ae2d5934b1fc502be3ad80ae83b70b440e7c5df0bc2016417b41c98d3e2de20e1c1c313a5071e0d2866e838709d45014099800202641358ea6837b148418641498a9205240ddc12907a6146a0dcc2d3043607949d38798836f17ec5d141a99002535a0d1c5ff0e950666028806e832f216c67189111931065602a821082f7090c599411d89fa04720bbc4fb005d018633086b700c1056e1bd874e82b30344069865882931c9423c40a5814a3cea0a2c07f01ee45220a1d0770bea3f5209fd26315fd04e60208356825b0dec2f94097812e10c47334127945228c41d98a1c81d3226c0744115ac1a0a52085c02b0f9502de05b914e820f1a7c4054085810a0e9207fc0032bc103ee001925681df1ad43ec40ed8fe6185a075c0770332112a06fd61128650376269887e81b31ee42c080d68143583407285c507ba028206ac5c50c561e146d840cd81fe1782058c0150be502be34988d90a3502ae27883c90efa02a61ee83c911dd028e27893170dde4e8c3be812e81430f24476409d8c8236c204ac1af01ad01f6378842700d501e6270827280eb)) (q (ReplayFast.packedGroup 6 0x20ea0989ec80f31abc363855506f500ce25590d1138a09fc1aa8033136101a630189db070612ac3064033a6de54144f2846513c100c601980312549017640693930bcd00c6849803080b3179c2ef85c70f5100c6034803129aa4a6c2d94053a8d60b12022c14d1a8500ce9b780972456000c041807900b201a401893670066062c029834f00860d5408d85b1008a02c402e8fff038636ac04c8151093a3c9c2f385df020a0154270405d86aa017404c849d0bce177c02a86930d1a171c27082b12021026669495b701ce064c0b38e1d0bcd01c62028ed080a748ac038803100d2014c02e407180d200c49b3922b0006020c02c807125ba04cc4048d2e80e300c4034805900f2000c915803326ce27b40a9815100e2101496e81331dce3b6c2958e788067027c034803126ce02640418de1014e1364915800303ae02b4733803302a63ba418b90bc814f48ac00180790086029c1958151110a082204cc09f010648ac00180790062032404c834f06aa010c022832b1b2e0894104409981060164064803100d248ac02e8003018e035404c8d3681ab04640c1806721463582064c03100d248ac02e809f02a2029c029c0c7037e014a063cabd155610c455340b184120caa053d22b000601e402c8031069e0d540218045065649bc1048305044a3c6a04fc08300d200c49b3922b000601e402c8db320aa01744ac815320c23b1424e8099020a179c021942526e9017602e8a4a81334b74099409780b216ca043c00316c5020e03c8059027a179c40685b280f3084c02cc03100b21d4490684a1053a163c32c405980f24b0c001803126de16442c6858f0086075c74c80590cee13640418087021605e404c8138810f4dbc02c86710cee13642c685910106035c153800329c9020e2c7803100b2012c3384059806201a49b7858f0086075c2c6859129d617cc043805880f301a401894eb0b5a19bc33b84a1057a01e42c8858f0be6010c045805880f316b433784a10cee01a40188555063208b48f288f90b2a02c203bc1110c7a2e92034c4cd00d219443dd947727c600c421d4069a6de01a4a93804280d31334018806901e201047c580a680d31334a3b803108e612648f24059a456062c46788b1134a25cc04b898c80a3171c2f2404b818e032432c40318b8a00c49a284cd2c1a51dc0258003057a177c7c5866f05820f1c9658341038e0c0425e81af0fd60d5c31081708097481c0184033945a556c4e040318b8a58340018031069e012c1558051261a01dc321866d040e4b442ef81f3045e01642f987a5104a16442d781330a9a4d5409d838d103a068400081d51d8200cc75f4051809600c4b0680511ce605cc22385f280a3569c26382b2809700c42e28f4f00961bb4ad385c52c1a39cc0b9834307c5012e025803100064dbc2e2862b04aa19dc2ef880d03f5012e01885c52c1a0b447fb941f01d6076a018c5c50bbe17142f0803104be171402585850fda13e41cd404b8b8a035477e818480631714968920d0bbe037413780d480430d3c018834b069a00842228069022a0a8c164802d08c20402010c021013e0e8c018834d069601e401686f5087a15e40d281ef02fa03ec0e4805500a2016402588b308ee4b04251922b01061b1c29181b5127e44fc53641b5a27e2d6a04cc36f2649020e21e808304a222cc23b84a30af202620d2c1e11d31027e1a6807900620d2c01687fd0fd6027c0be86b102eb48ac79f4101813e528c237402180620d341a58079005a008408087eb013f132ca51819908e901e603c93fb258a082a03cc34d006207fc74c84f90ea600c4106838f0666082c0ba8575069210f40da85f304421caa018c34d006204542f085e71f161a4c34a868d0b923a641c7807902ea4b142ba8349087a23140da88f0806307b40188069888a07341f782230c520b0c0b98645034a1d3c04f4031869a00c41a7806903561c0c3f5874f0107005470f845c80d300c41a6834f0ffa1d9c03482c10576020c3a78173244101a61a681ed069e00c43fe8767248619c433b827b06761d3c1538239234e01a423a433b82e651bc42e427b89a20c04154857302e61d3a078c0f11f0d026641490d9227e1dc2018c1ed0696024421e8441004215b40f78031003202640b841ef804202443488349013306d42f983230ce100c69c0834b00420e8c220843d012207b41a6865b08aa0d3c34c8333006209448f2873f099611a423381ef0b36541439585f302660a0404c81a111be1a8c45240998002026413d8ebb1d2e174c75942518b3e06ac39541ef8ada15e42178585106248ac3e3833b28a107b61a683a5088a3a6412881ef03da023c1d383a3075a167c3a78a230cdd0eb61d28445087a47941a683a5088a0e9c74c8251011e166c3a743a7869600821d2c34324410e7e0018b2c873b1a7c591439b8ade177c99a84670b0e4c2c8f24397823e2c8a1c5d43f121e064a1c4c9eb05db0e2c176412186e60b44090415b8f7219d40ad874085db275c1c492071a6a279408889db038a26c41a7835513b20bb44e2438ba8d609fa1c4d22b13da4dbc42b826110a6511c08885bf045a08cc08386630f2a277449c89e7075217fc198410793b60d6c0834387a8d227821c1c35f069a2762083c9db020e27621bdc9e1244a068c4ee43798be604da1b0d32d087227bc27c952d02aa) (q (ReplayFast.packedGroup 6 0x2ec0c58969131a26944c9897309ba10c425490ba80a30f24028403b8d6a00c401d81ab1a8a541406582c10cee03dc16940cb8e6e212c33580d7036207a437140b9880a0ff46e6404b87ae0274018803b0e6e522405c9273019642bc237847509a2012a04ec5c50bbe414c8498641013a1714b0680310d6a093401d886128fe0a841be83db04ae12fa0dec1cb010506d60018b7e835334a404141a5a98a2dba0d1c22d0d9106860d681af1cb5066e26e95671ee5061e0e580ac830b38f41b282691f1d05a6928816883070c4c175925e82e3471c087957282d30794963411d9b0a376c2fa8dee8217072c1a940958926025202ac2eb0266144c02a812f07a2042c14a411b806200ea077c11f00f1038e1ca911e8197175c07740ab8e1602f2051c0e30de5024e0978059828e1ae4049936301460164001813300461edc9b784fd03a621442c78411002e00a408d8579075248ac478915b1052436405e870b12b5028e049922b22860bd2049c0590a920c3202cc0030266144c051403b82d21adc39b8581007617cc04f86711a6a024c2ef85e700b21a540a381830a79024e01d80cb0e6e16042f9867701e603dc338862f1a6a4b0ca35817100823a6405582d106e649fc1a781cf10de15e42cc85b90bba055414390a324560474049819b160504760d08a2c815700ec39b85810be634d496180cb0cee03cc0208e9902e24d9c07b86710c5e05a404f946b0d6e000c9578185030e02a4055872305aa556424e87770af216e408e922b02aa2dc40cd80930343292c2b38a3883372c5c2b38b0c830f06140b48737007616042f98d3502e219dc9b392af019603cc020946b2632447410185c3290e51320c2c737007616042f98d3502e219dc9b392af019603cc0208003028e02a410195872899060e191884c82e300ec3dc8738807705c4482816928d6062c2ad803a82e351ac0b84177800605ce91588f682e35834048922b06a105a69128149800604f603c80ad027748ac0e58b5082370fcc9b181770a81045606091e2821b275c1cb8a5e820f13e486b41018bf617fc0f140f1800602f2075c29d0489039e278849e81c303844d789cb038a2732070c21711ca295206ec2f7141103660018b4080970644463403ba0c20bc4046808f011602447be90191cd600ec7a38307060a3fb484381d901b23bc40c3831f0e0e184448a86d100950366830803b1e8e023c80c8307060a0a2c0469565210e022c7358f7d05e203648cd8181049208b481740d99fda3ecc8c8935e8077022c735808f203202347be802320c20bc441c81030e5e46b439d803b1de2036418190872aca49dc146935f030247e47d940d9811a3df441c873522ea023c80c879b1fd900ee178808d1efa20e439787110206024485e808b1cd6023c80c9061030e00ec07082c7217e55941818fed0a1e0e4c1c890b121f6427206ac4370d91033ea61844c81971cdc06c40c9873209ca063c19f2b2902f69158ba2816f008c26040ab87a202aa059c00316b902b60208007a4562e44a85922b1722001c0569422800f2d240038b8f0c062b345c986a90c6e06a41ad8296815b001c5c7860316922b3404c922b1722152c1a9869f03462e2c94383a9226a02b44018369172502b634f8007171e2d2456691352936200c5c1847d29ad001e04c80b30b8a02b49158b9110a651ac05b80070f4a500a003d2870b8a19dc7a7846709ba54d400340b79692026405992d124d60a941b5405d81ee0172059c0ad16b62e2c2ff85bb24562e4419883b72a0a0d4a056d22b244a2e4204cd22b17222d24a3580ad171e044431885bf159a2c9c059835b013102b69158b9128d62c9c08885bf159a23a405683530d3e02dc04c8243021a1c045c9862f090902de1a78730815b48ac05640b38cd205a2058c4f1029102b6a828b90813f0fdc2fb93088133000c59c406d9aae0ff46ac40618bfe180c55b401d8132194433093df0d6e033c13680610ee61e9c03681bd003902662c480bc8107000c03cc06900660e24056806900660e24176809700f202dc04189e6812f00cc4ee809f13ce080403cc0692a4a041a019c0690066279c03c89eb01070b3c041407980d200cc4f3939113da508c03c946b13ae277c4ed869d10a6044408385bd0aae20a44ee94e106d646ec1da878f06aa0d3c06589c503362762019c27f006627ac0189505020d00ce91589ed2a0a48ac4f689db2ba648944ef89dd0c064ef401940698162541404b89df2ba627bc04c89eb0166031c4ee8069138a276c1579540816702c404c89eb0c060afa04bc9e1013227ac05989e7018e277430480c9012e2792064c09913d627bc7f294190c5e18cc2bc857d022213944f140c7a44a02c2059c9e1018e02cc1b089da8167278c059949a818f04440638355138a0d3c4ec824313de02644f586332ba60812063c0b113624dbc28340b1813227ac056c79713d902664f780ad0132279c0188106815b27bc994950513d9029e2e290da813302644ee809f8bfe16ec9c889ed06621d2c1d48386813348943da40838106025e9c889ed012e15642aa89dd0e96278204bc9db2592026486c82af138a0d344ec80972a8627ba04cc69d2676128c2db4097a72254944f64083a72227b435786c7272227b42a5810680f301e44ee936d0d3a20ac041407993be1f0c3f4881f00f2) (ReplayFast.packedGroup 6 0x6920f6c041013907a600181ae83cb43344c8868d0b9a0ada0d2c1a5035e058c21981b083ab4b0c41a401d84be549401880c9116e0b8403585d1000600743b09425016a18bc2ff824103aa091c0d941e3895201aa0f0c3770d6a02ea0b6c16d0169032691580c8810348ac04041dba4560c9203bd22b00ed076691595a083af48ac45f41b7a45606da0cbd22b032d0626915818883ab48ac4de41d1a45655fa0e7d22b11e5073691588b0838748ac4c941b5a456250a0d9d22b16e106c69158b50835f48ac59e41a5a4562cba0ccd22b16fd06169158b1082f748ac5764169a4562e920b1d22b15a505869158a7482b317fc03540d78b3202d2039c073039e035a0a9c40f0169053eb0d80b4829710bc09cc56f0169047e28480b4818b03143bb411d876601aa080c74d148503ee41880b48193000c5cc40b98172032420383fb1cca3eac13590288193040408e84011cc209ac7d240b9817203241fe90211f4609ac72f40c9a05a3ebc1358e688173398c812826b1f4d01c62468239019203ea036c06700da102c0a9807080db047c05c855f00d902e605c8dd8823f371c1fe8dd2801b0d3c006411d9f4209ac72e410f9aae157c6e3406180c201aa080d0230802407a07ed203223d036e00e80b48037006400d85ce81b3151c83040b580062d1c00180b500f24dbc0c340c587920f7419b40b78c0601aa05ad22b00062e1a059c4ab00d5028e1db806a813f000c5cd40878c2a21ca035c041010e028c00481e301b202cc157806b013e000c59082e916c902ce0018ac6814702cc06c80030d3a01ac5b28ac729c2200c41d80a303c604041b440a3800601ac5b2808728d60b8ca1c8b2080d7021ca35806b297e021a035c0031642010406c800303e2021c03580830012078c0018ac7055e57bc59a81bf069e299204fd46b010d02660d280ac810f48ac04340978c824f4c0e94089867216ca040c5bb0b7e33a2029ce3d030a09947244037835e0d1a01ac00307c100ce37384a10dc9008e0198a67023e2d9a004c0030062075c004803b10a6014ca1185270d5e58049128599004606c401a81c301322d045a38b4329a2044201ac0090062075c01d81cc80470054011818b003e04d4010c067012d0026044809f0aba51ac961805303ae1aec01885d10cb64894884854b0a46165c1a080350102149c3a98f8b0042134403f813906fe1d9c26a818104ce17cc105856d08ce19c407e81610bbe18bc15385b9006e0024041814f1172183c0b1873b0fdd0226912805301a600c41a08035010205643a98f8b094619c404492c3036615e42a59403045a1e942f382df0752046404180ad039644dc0e3409f80a600c4393403580a602041a0803109ba00d4aaa408d8e3a0472029c05303ae000c96182c1057651ac04485510d62500c11687a525a2179c34986950b8e3a64158854505ba56dc04f8271069202340c98138811b00c402982c10576022435885510a96500c3d28693045a171c158854528d6027c138869503ae4b0c9688e992b6e0d2400185e705ba16e404692350cde18bc05181f9010609f46df81531d99028e01b8083015a16a46dd81532b55027e7b98e5b0c2a008c947408d845e08cc4614089a66608b436640538cee4424029842300b9014e884946b258619dc33880531a7e105c11c80890ea65632044c20d0cee105c338849503ae00c4129955f267e0224935809f2ae1022624a816880a74424a3586770ce20224849808d00a64a6c32080a280a74424044808d0cee119c02940a38062557ca9a80da811b19dc921841d05990226912808900a719c433b910928d6014c94385df0b721a4c0eb85e70062000c362862f0a961514adb8571016a134405b834f1d0609d491780370012020c04680a3186203145734037806e20b4165872d0396031462b8bb906ce2fca062c69f02f61c0205bc199051d02d62ef92870d2651ac02991090d8a1514adb80310ce219dc0eb80030bce125412994f31c3a196417f8759069e020c05a8a63127e08da05ac03103ae028e0e58098811b042c0e34089a21219dc20e92c303ae00c402980892c1a171496881d12b221b1425f802b0ea627d4a7980b523b5022688492c300a61b1433b841d28d6000c338849503ae0224140821f1a22196424685dd1cb600ec0b891db253206d403c4053847a014c11f4089a21219dc20e946b258619c424a81d700620224129821f1a2219641ea848d0bba1abc72d803b253205c48ed4089a21219dc20e946b0ce212543588089011a03140d88158811b442433b86b103ae48d4a3580030ce202343ac95b7029614840c9810f016e1a644378138811b19dc1eb86b11f160f1c0eb92352586000c2a2869309fa1e8c2f087a90eae513404688e10146019c7718e931dea0bcc74041af866a17b42f58fdc812b02540d7828283a719c415c86e4839f167c93741439206050a0e6c353037a071e0018b448387000c05681cb00f106d63579601288e000c7c592250362008c0c5801f0c2a04d403341b1a44a1abc105809f09fa0de40d5c5a30c76578a04ec11b013a48ac14c409d8076000c79b809d245600c400180ad02222b4c5a886cf0f063a7c59e834f24b5032e91581b48177580406b83e90ce20a6c372404b835e0d2201dc09d00961cdc97892af013a00c4915804b2a0a1cdc97888950076)))) (q (q (ReplayFast.packedGroup 6 0x4b4411580c1003e0f7440683d707924b0c070802f24a2194c09283810a9600da070c3d104ee030c9288d5b0d1a0f7400f92c30496000c070851322361502070c3d1003e0f7496186830a960f4413b80c304624b4406083d70ca64944115880d006f00dc9f2819681bf41642af8f6281730a542a380a4816b02e405a80d5800602b2067c1bd017d02e60de80b9017f000c0d840bb87a2249205cd0fb0a96450ca8386b101cd02d605a84d307a248940018290816b4dbc2a380a7014a000c1e483dd03160a549618381005a1a0a053c1590191029640680d91b5e01d4934904c813b06c404ac09502c1025e31795030dd102560df8078812700cc09c40438086053a048c033009d01ae1fd806a811f1004035408b87fe01aa043c40300d50206204806a80fb10340354075880a01aa039c40700d501c61fe806a80df102c035406d896201aa02dc60900d5015e2ae817e809f15c405a404b8aee02d2021c445016900ee0b780b4806713e405a402d80ae024a013c6b5035500962e880e8804315e42be8152803b00740128021087202d2012d15b014e3cda010c0bd015a008403586030d6a18fa010c01d0042121c1484021803a008424380c8804349cc0cc882f0fce02f40568d4128ca07dc0fa83a9076206bc9398199226a200c41487c1039e07f42bd81b121a20ab425184b508de0214a73401d803a02f431882e0803b098c0ec82e1017a02b400e8f3704090076939806b0962180c9eb86650cf603b4401400784c65094041813b000d006e00580428033000c0b44015876a01aa005c00b003651ac00a80b50006010400581a703b2006c010817705c203248ad85bf00321c04716862f0862056c00e40218016008200cc00b003651ac005801b02ee006200ec0030365006639b85810be50056005801b0d6e167400a8e1f003202fc01085f30039008608d801a803b002c00d80151c3e006405f87b90fe20104345800b00361adc001801502fa007470f8019017e05742ce87b90dc24ba4226943306160bf431a401d8016005400d86b71c3e074a00cc6b70b3a1ee403940158016006c08d80150016006c35b80970f72582c2c093d50d1619b43a7870d017603dca3587e3019202040c4829e802b002c00d86b70b3a19dc9ea80150b3e17ca00ac00b00361adc2ce867727aa04b4937400b802a002c71d40158d6a002c00183752c0219dc00a82330d9205cc424891c802b005400586770582000c36388490049005600586770582006400a869700f60b6416b834f00060074364823b004206a4432802582e602ea010c003032a00ec3d0401d8016000c33b82c106ea00740b98032803b002c33b80150d2a1e94001801d05b200641a78615004a05949128020804b005400586770d2a1e94160960106ea01f401286e706ee489418a40258a4601f200ac04f00164b2c012825b0006580433b802d002a009c045809102e601d436386c90d3222b4239823300fa14341f3402d858217cc01683770095013e00592cb004a096c1ba834f0cee0b0404e802d03c202541a44025801619dc0128375058200ce335802d8dc61b9c1bb83e88033002c96586b7086a0dcc93f8033064223c2005c00b00321adc08d843506e60b440ae927f094e0d3c190868b00b500661a6800b03ca0d3c35a8375056e0b5c00c83770c0a129a00cc2b7004a074c336801900de075410a90cd003a1c34036806a8017212400586b506e9002e016834d001500b669a815f01f2158a005c07100161d3c00e870d009e09840cd80c30012000c1a78239258e00b41fb800900061abc11486c923f201ac00e8087024218541b885ff00ce01e2043c6af0d920024001822928d6021a02dc17921ae044c893404f80e2002c386806b05c2016c07c804f019217fc44394f680b7002c3a7801d0e1a016a038c01d00161d3c38680f700b70fa4ab3924a801700741a6834f001601c435786c70846007a005c08f27a6062c048801d00060d3c02d800b02e61abc363854b11c204c47578ef71dd2184c36d409d803a0024038c1c3036a07140e6405b802a00940018239042200240b9404f8012027201fc0030149006e067803f034a1abc004801d0006489439b806b0d8e013c00d869709fa13ec28e865f0f121b8c96b93a10526010432386c90172002c02d8231287e0e2c036c3710d46038202dc1a500121abc00192250d8e09d439b804f0036147437192d705260104067878909fa1a5c27d803f0cbe4e8405c800b00b601ac05a807100da020a038d4a306ba0adc03840b98d5e1b24004801d01720c241ef404f894a0fda00dc041034a1abc0d580030d8e09d42a2801b00f6489403580090d92214c02780d501d608cc378800b05dd035633b80d50471013eabc802d009e08a416d40d5803e04dc785401b834a489406786af0012000c8b4825d07ca006416d921b10a6006a067d505034902e60358e3b0de208cc118943f071602e2010c06b06e217fc01040b981720382052d16907c9016e0019375020204d40f78238807f069402d803f255e1abc00180df019d00fe0d2803f0d5e035201fc19d007e0694357859d0006519c92184cb288e19240d193c50e560d5c11385fd014a0b9a0cec1ed033907be00c82b683db48940d2419d86aa067201fc05b034a1abc27c803e834b06940d382e0834b000c0f6915b0082) (ReplayFast.packedGroup 6 0xd3c099407784362c8c03786ab0c4501ce001805b015901c63f0953880df071c1b18b22809f001419395b70a4e013a026c04d08ed01ae002936f0029016e9b7800480b351ac00240218042136a02ac93d0dee01c415a95ae80a70d747144047a96e136a01cc06f00e2375201bc03700fa01cc0478dc4806f00dc6e7806b1bb500b6855808b1bcd006e00d8039008e0144037802d1ab9014684a855f1edd011e03e8073021d00e601c807d00e6373201ccde500de426200dc0e107f2020400d40378102021c848403180da4f5a00cd4030009002e002800b07bd00560e3810b01b9002e00484da800b0044002400781460052002c003013a001400380190006002c0208162801702fc1a7803703d2032c13c8680800b00dc002800b00063cdc02080968017000c0594005869e07a40058355000600c400280c8806f03c4005c0031e6e002c04a401d8af20242003c0cf000d005602d85d4800f002c00180bd000e007406a800303660d5417080db0862000c00a8631281a1fdc40881610cfa00e2003c01d000602b400180db05c206cc2188015065a07640b18037000e3cda01bc6310c3100c60058003010a06c200ec041000602b400a832d0006002c0d880850192171406d92d1250e0ca417c831b0b2616ca00ac1e9069e011a008c011006e54140538003002a541414a8031003a00dc02880d90159014603680bc806300c41a780512a0a0cf2028d505002a0a5406c4031802a5414029401d80060054a828295003a036419e401d802a541414a80310082020c1a78051284a0072029c00b052a014609186d880635414018805102ea00dca79825309b6002c00a83852a0a0d3c14a8123207901460189505006e005405c86c0803b0224005801c8063541400a805880373dec860855f21750046a828015052a0042009cd311dda01d476e4011806e5414041801327ca4c8c00d819709b600447608d0520b600540a68f2920ae56dc293852b1ec6047c82c904b017a02b40d9855f00e21fea00dc0372a0a004c9f2801a802700dca8280130062006e00d833c802754140098219067a181c009c051024a014c3169505006e014c360819709b6416ca82803700a61b040cb84db09e2145402881250256004c00a82311c52426c6f3834f011605cc16d90ab015e14a434c405380a20494a828013006e00541e48513069e014c02a80bb052a029202ac05500b30a5482d405583161ea2029d505006e00540cb9425052a0dfc091903880a35414009803705ca014c1e4851300aa177402894bd016a415c047904d1276075a029d50501d9014602a80d909b6065c82d4013802600dc2f385130199004e009834f002a004c08295b724921d641a580d1049e04bc1ee80e526621eca009c105002a13c4741804100a2004c1eb81dd01ca56dc3ac928b22c2034c50584748027014402980030082041401b9505002a56dc3ac928b01a6209408f801301be006c1ab4053802a5414a3d4037912a00dca8280478006027201bc4f10a92145c0928995078206eca8280c90082000c9398173005e00dc005834f0d3a005414a8123008e0aac10781b0808f0dfc02381df03b6105411e4047800603fc11f81e7008e014c0b14037912a15242788515075254140648003015500b66ef855f1bc900564318015102e005402c932327ca00b403b801b032e136c9f684f10a36020c01b8311028e02a201bc01509e2146c99193e50036065c26d85170d720104a1f807f069e064c06080c3018a02a4ac4816d05f202841708653006e249a03bc05927ca0cf202cc077024a01640764077802a000c0a486c1079205cc477402d912a0056001886301d2010406480eb005a0494094801500ee02c409e40898112061203bc041088605cc17d4015805a03a40948125008203ac0648015132a0f041d4817305f601dc00580aa80ef01dc06440b1a84a01de170816303a201dc4844015814e0104064802d0d72038c1d58547036600540b984f1015a507417081b902c6039c05840e3808203a401681290d7213c407186c10a8e253409f80f50a81038e020802d01d204a435c84f1036603e40b9851324c6038c09f83ed01eb03f418780f481f3032400a80f901ce02b207cc4db032e410a076c6c1067900b6074802d0d8205d2075c0e9069e03ac01686c081d70d3c19e40e9a7ca02b4a83813b0105039e005915b02d206cc0f18811227e1eb42bc857d0296117a044c1cb02f5021604481b30d3a174405e8163039e0abc41494e1105e1f0440187e7052203a4240870b1356201c99d82ad015a06641d48015075e0eec22b81f50c7212bc06d93e9010a0d62044c0890d3a02f404bc16302d20a240d840898362058c196801d0b1e1a7405e8097036e201a002c163065a007405e8173000a15e40758f370d6a1b8c373862f055202240d892b70f7500160b1832d003a02f40758f3701ce0b840ec800481cf036c0738f3702c603b421784c9261a02dc3178807036103b687780da81d7058c1969425003902560b4809501d6455c317925d036103ae3548168812b06c404a835f01670d3c0d740b1816202ca074c2af0bf6153a059c69d017a06c405982af00b64cea073c4e90195037e26d819701be4142027c521009d00960128126816702f405981b281c337b44a38d60808b01f40478044806f0f4413b80c30462)) (q (ReplayFast.packedGroup 6 0x440058003039201640008007038e2b2c5c0806f2709001e008800b0006072402c8001000e027c5a58b292a3a2b3a005c003011202d40088059007200040028b5300b602b4036806300ee045402e8085046a087c0468013016e00cc0a880191e950016001805b015a072c5a7400181120034008800b013a022c0028107001e035c000857902aa0ea489d8014801f0164adb803d008a01cc2a2400d801600041d4800501f6526c00f400b80220004045800500b200f400580fb02ce00fc01c800f001a16842d18527002e0d3c2f487530036082c90d81170b8a0644343831d022a11ca00dc011011600040058167002e016401e803f069e000c00685270a4600e434a82db016204240c9846d006e020a00bc01100b200f41a78034801b0044000800b02ce016401e803f00720034007c00309f613f43d193ed005d003602c803d01160d3c04b85450002494c925400b8016027402c803d01ae00ec17f400b813a0004005800f002200f412e85c52255002e000800b013a0164001803d002e0d3c00682ff22d21bd200bc011013a000488e800e801b063c239400b8022027402c8005007a002c08a846706aa005c1a780a90052097412c926b0d0d00060028059007a00040328115014e005c006834f05fe025400d80a9005644ac023861d0de9006e008808b000a016401e800100ca00341a782ff0a3a0d5400b80a709c603cc07b85ef0006064c02390f7063a4a1c03d80af0471003600880050002019400b800d0006014c00a81c101460dc494386db008618c401880ac802f016401e80d701f64b5c19f82fe801b0044002949b002900060018005015a0014000801b287e003400b8193003e01f401180250086426a012c0a30bce0dc2011c005003650fc0068001002e064c03681c0803f004400a40178022000c01e8a43009e0db481340018022003400d807d287e000c06b80010326046402485e7028a0724012800327b644bc00881c9105d0006008808b000a148c06b8579001a006ca1f800302660154000802708ee01d405294e301590006008808b000a147400680010a4e000c0998117003650fc291805500a615e400f807d065e01d489f80ac801b0044000808b003650fc02c803d02aa56dc04e800d0d260db42a2857901ae008c00b807f018200b42e2868702d6017c035402d8022035c2bc943f0006009c27485650f8a44bc282804d0149009e0088003039250fc0268025802200141a981c70af2072c2ec913e804702a406b400f869e015a006c09d00b200f434c804f0a3a003408340018022000c045801b00fa1a5c34a85e303920094020804f000210bc011857901ae009c9558847001e0554976400f80fa50fc047800500aa064c030800f135e29540e58a58804f004404580050d2e1a5401280230036013ca1f807d00b2178c6e88193002a07040038370804700f496b80ab0a89000634b800101ae01140254001803650fc238802d003650fc2388695004a013c34b802700460002027c011000600f4aa58a42804701f434a85e3287e004408c8003009e026c46f8023091201aa027c03d03260d3c8958056804b0044001808b000a006c03e86950bc61a5ca1f8523008a4cfc0258471005a01440508187004900b600280030131006e045802d0a3e148c1b688ad008a4cfc00d804a808b4b5c02c803d068a1e72021c0b702b207040048370806f010c01b831080870c4402280668027022400980590c6e0e7c00180590086004c31e862f0012044459480910d3a19bc338804f0556021ca4a8fe08087004c02c8003163d004e0018089017218dc5a78009169618f408882f10da218bc0ac809100d219bc338804f0576023c0438fe10da6050c1bf952f04e206b4033892b0086004c04040b980061b4405a8068808702b4a79857d008502d602d81868167004404480a3038d013e248933f07ee0e843124019809e0062058cd5b003102be0c18018815705c400c408f84660062043c227003101f61188018805b109c0164037806e023c03e8d2c806f34dc0438ee2805b00dc01640a9813a015c1a7956e814f168424a924a814b028c08e8b6a8127055c086836314c603bc0e34085a1f60292019c08503d615e42be80332916024a052c491267e011a038c0710fae2d4a03ac21d03c601b455240538d3e01aa01cc1ff00a500b603a8039005901d66e4909b00ea423a01fc34f007d02860e380a3023a30e2028c05121310016a92800480130024002409d8342001204bc27500090256177800481230d04002408ba8460012042c6b1000900f635780048027155400240018032021475b8eed002608ac1188ea11d360a14044943f000217b42f88eef1dba02dc99f925308b600f2044d2250009021600c82330027000c009831100f101ce1b688ac8027004c2958eea8027001400985510855018e0028019064e0076001801d00e20d3c042401d80e6018c00e80031d923ccc0a6807880e70214031800300e60224045834f00e1022e83f852720f9022600c85790afa0d3c038804f21090216001808480c7000c0318085890601ca031c0050da2018c00c401d800a007400186d1003204cc031c32700c500760028019064e000c099818d000602140388019026601cc08c807720fa013c79981811ed2067c08180c70e7a465c0a086ab003a47ca042c0030103) (q (ReplayFast.packedGroup 2 0x2d2c04481590ba90006004808300060044000800700b20014049834f00e1001e044805b015a001c000800b0396004405682f1169e2d4c03686ab08d600748f980210221002e05681cb016e2d3a003c00500b20044596839d163e04349c2835515850016001805b000e0d5400240078e4202b2002c0050112) (ReplayFast.packedGroup 0 0x18001016a01e2000c001169602cc00881c70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33759 : (runProg 6 (evenMask 217) (s33759,get4 s33759 0) p33759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h51 h54 h61 h64 h76 h84 h94 h96 h107 h115 h116
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s33759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R Z7647 u28 28),(R u1 Z4 1)⟩,⟨Z897,(R Z4822 u76 76),Z897,Z897⟩,⟨Z1824,Z5528,Z1824,Z1824⟩,⟨(R u51 Z2671 51),Z6893,(R u51 Z2671 51),(R u51 Z2671 51)⟩⟩,⟨⟨Z194,(R Z4040 u76 76),(R Z7789 u116 116),Z194⟩,⟨Z1129,(R Z4966 u96 96),Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z5685,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z7051 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4322,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z6457,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7203,Z3341,Z3341⟩⟩,⟨⟨Z652,Z4582,Z652,Z652⟩,⟨(R Z1602 u96 96),(R Z5381 u26 26),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2426 u43 43),(R Z6814 u44 44),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3595,Z7492,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z7707,(R u65 Z27 65)⟩,⟨(R u84 Z997 84),(R Z4847 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1859,Z5582,Z1859,Z1859⟩,⟨Z2761,Z6920,Z2761,Z2761⟩⟩,⟨⟨Z288,Z4076,(R Z7817 u116 116),Z288⟩,⟨(R u71 Z1169 71),Z5000,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z5714,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z7102,Z3018,Z3018⟩⟩,⟨⟨(R Z461 u26 26),Z4416,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1393,(R Z5315 u26 26),Z1393,Z1393⟩,⟨(R u107 Z2219 107),(R Z6729 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3388,(R Z7244 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4692,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5414 u26 26),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2444 107),(R Z6837 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3656,Z7539,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z7741 u28 28),(R u1 Z43 1)⟩,⟨Z1023,(R Z4887 u76 76),Z1023,Z1023⟩,⟨Z1902,(R Z5615 u96 96),Z1902,Z1902⟩,⟨Z2853,Z6975,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z321 71),Z4210,(R Z7846 u116 116),(R u71 Z321 71)⟩,⟨(R u84 Z1227 84),Z5056,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2059,Z5777,Z2059,Z2059⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7132 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4462 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u94 Z1478 94),(R (R Z5340 u26 26) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u107 Z2239 107),Z6756,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3447,(R Z7276 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u16 Z771 16),(R Z4749 u76 76),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1740,Z5444,Z1740,Z1740⟩,⟨(R u57 (R u51 Z2522 51) 57),(R Z6854 u116 116),(R u57 (R u51 Z2522 51) 57),(R u57 (R u51 Z2522 51) 57)⟩,⟨Z3733,Z7587,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3998 u76 76) u96 96),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,(R Z4938 u26 26),Z1075,Z1075⟩,⟨(R (R Z1948 u46 46) u54 54),Z5656,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,(R Z7014 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),(R Z4276 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1319 94),Z5223,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2080,Z5848,Z2080,Z2080⟩,⟨Z3257,Z7155,Z3257,Z3257⟩⟩,⟨⟨Z620,Z4504,Z620,Z620⟩,⟨Z1558,(R Z5360 u26 26),Z1558,Z1558⟩,⟨Z2313,(R Z6777 u116 116),Z2313,Z2313⟩,⟨Z3521,(R Z7355 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4789 u26 26) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z5498,Z1760,Z1760⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6872 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3763,Z7615,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7661,(R u1 Z12 1)⟩,⟨(R u84 Z904 84),(R (R Z4828 u76 76) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z5536,Z1831,Z1831⟩,⟨Z2678,(R Z6897 u44 44),Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4048 u76 76),(R Z7793 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4979 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5692,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7059,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4368,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,Z5275,Z1376,Z1376⟩,⟨(R Z2161 u46 46),Z6597,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3355,Z7208,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z663 16),Z4638,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u16 Z1614 16),(R Z5396 u26 26),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2430,Z6818,Z2430,Z2430⟩,⟨Z3611,Z7504,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7716 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R Z4853 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1868 u116 116),(R Z5588 u96 96),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6925,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z295,Z4096,Z7824,Z295⟩,⟨(R u71 Z1175 71),Z5019,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,Z5739,Z2041,Z2041⟩,⟨(R u57 (R u51 Z3029 51) 57),Z7111,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨Z484,(R Z4424 u96 96),Z484,Z484⟩,⟨(R u84 Z1435 84),(R Z5321 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2223 107),(R Z6738 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3415,(R Z7252 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z4724,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨(R u16 Z2463 16),(R Z6841 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3670,(R Z7548 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3923 u96 96),(R Z7748 u28 28),(R u65 Z63 65)⟩,⟨Z1044,(R Z4893 u76 76),Z1044,Z1044⟩,⟨Z1914,(R Z5634 u96 96),Z1914,Z1914⟩,⟨Z2860,(R Z6982 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z326 71),Z4240,(R Z7852 u116 116),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R Z5197 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2067,Z5785,Z2067,Z2067⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7140,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),Z4472,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1499 u125 125),(R (R Z5345 u26 26) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2270 107),(R Z6760 u44 44),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3470,(R Z7290 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u16 Z776 16),(R Z4770 u76 76),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1746,Z5451,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3739,(R (R Z7593 u28 28) u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4006 u76 76),Z7769,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z4942 u26 26),Z1082,Z1082⟩,⟨Z1954,Z5661,Z1954,Z1954⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7029 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4288 u26 26),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u94 Z1326 94),(R Z5237 u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 Z2089 57),Z5858,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7161 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z629,Z4508,Z629,Z629⟩,⟨Z1574,(R Z5366 u26 26),Z1574,Z1574⟩,⟨(R (R Z2320 u46 46) u61 61),Z6797,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3534,Z7365,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4795 u26 26) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,Z5508,Z1764,Z1764⟩,⟨(R u51 Z2616 51),(R (R Z6879 u44 44) u116 116),(R u51 Z2616 51),(R u51 Z2616 51)⟩,⟨Z3780,(R Z7625 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R Z7671 u116 116),(R u1 Z18 1)⟩,⟨Z915,(R (R Z4836 u76 76) u96 96),Z915,Z915⟩,⟨Z1845,Z5549,Z1845,Z1845⟩,⟨Z2719,Z6901,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4059 u26 26),(R Z7801 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4987 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z5697,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z7064 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨Z2171,Z6715,Z2171,Z2171⟩,⟨Z3373,Z7227,Z3373,Z3373⟩⟩,⟨⟨(R u94 Z695 94),Z4666,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u1 Z1666 1),(R Z5401 u26 26),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2434 107),Z6823,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3619,Z7513,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7733 u28 28),Z35⟩,⟨(R u84 Z1010 84),(R Z4862 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,(R Z5594 u96 96),Z1879,Z1879⟩,⟨(R u51 Z2826 51),(R Z6949 u28 28),(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R (R Z7828 u44 44) u116 116),(R u7 Z306 7)⟩,⟨Z1202,Z5039,Z1202,Z1202⟩,⟨Z2047,Z5748,Z2047,Z2047⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7118 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4438 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5326 u26 26),Z1461,Z1461⟩,⟨(R u107 Z2228 107),Z6743,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3425,Z7258,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4735 u26 26) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1720,(R Z5431 u96 96),Z1720,Z1720⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6845 u28 28),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3689,(R Z7561 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u76 76),(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨Z1060,(R Z4903 u76 76),Z1060,Z1060⟩,⟨Z1922,(R Z5641 u96 96),Z1922,Z1922⟩,⟨(R Z2873 u115 115),Z6991,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4260 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R Z5204 u26 26),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2072,Z5817,Z2072,Z2072⟩,⟨Z3211,Z7145,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z551 16),Z4476,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5350 u26 26) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u107 Z2276 107),Z6766,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3491,(R Z7316 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u16 Z780 16),(R Z4781 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1752,Z5462,Z1752,Z1752⟩,⟨Z2560,Z6862,Z2560,Z2560⟩,⟨Z3754,Z7599,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4020 u76 76),Z7775,(R Z162 u20 20)⟩,⟨Z1105,(R Z4948 u26 26),Z1105,Z1105⟩,⟨(R Z1973 u118 118),Z5666,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7041,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4304 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5869,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3322,(R (R Z7168 u44 44) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z638,Z4540,Z638,Z638⟩,⟨Z1591,(R Z5371 u26 26),Z1591,Z1591⟩,⟨(R (R Z2344 u110 110) u125 125),Z6806,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3548,(R Z7375 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z859,(R Z4799 u76 76),Z859,Z859⟩,⟨(R u107 Z1793 107),(R Z5515 u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u51 Z2623 51),Z6884,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3801,Z7631,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R (R Z7683 u44 44) u116 116),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z4841 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1851,Z5571,Z1851,Z1851⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6907 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z268,Z4068,Z7809,Z268⟩,⟨(R u71 Z1161 71),Z4994,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z5705,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7085 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,Z4396,Z440,Z440⟩,⟨Z1389,Z5310,Z1389,Z1389⟩,⟨(R Z2186 u122 122),Z6720,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3382,Z7232,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4684,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1694 65),(R Z5406 u26 26),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2439 107),Z6828,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3642,Z7521,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R (R Z7737 u28 28) u44 44),(R u1 Z39 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4881 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1897,(R Z5602 u96 96),Z1897,Z1897⟩,⟨(R u51 Z2831 51),Z6962,(R u51 Z2831 51),(R u51 Z2831 51)⟩⟩,⟨⟨(R u7 Z317 7),Z4196,(R Z7832 u116 116),(R u7 Z317 7)⟩,⟨Z1212,Z5045,Z1212,Z1212⟩,⟨Z2053,Z5772,Z2053,Z2053⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7124 u44 44),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4448 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5333 u26 26),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2235 107),Z6748,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3441,(R Z7270 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u16 Z759 16),(R Z4743 u76 76),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1729,(R Z5439 u96 96),Z1729,Z1729⟩,⟨Z2507,Z6850,Z2507,Z2507⟩,⟨Z3708,Z7570,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u76 76),(R Z7760 u28 28),(R u65 Z71 65)⟩,⟨Z1070,Z4930,Z1070,Z1070⟩,⟨Z1928,(R Z5650 u96 96),Z1928,Z1928⟩,⟨(R Z2877 u115 115),(R (R Z6997 u28 28) u44 44),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z334,(R Z4266 u26 26),Z334,Z334⟩,⟨(R u121 Z1280 121),Z5211,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,Z5837,Z2076,Z2076⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7150 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z605,Z4490,Z605,Z605⟩,⟨Z1553,(R Z5355 u26 26),Z1553,Z1553⟩,⟨Z2285,Z6772,Z2285,Z2285⟩,⟨Z3503,Z7336,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4785 u26 26) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨(R Z2585 u54 54),Z6866,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3759,(R Z7610 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4028 u76 76),Z7781,(R u84 Z179 84)⟩,⟨Z1114,Z4952,Z1114,Z1114⟩,⟨Z1977,Z5680,Z1977,Z1977⟩,⟨(R u57 Z2933 57),Z7047,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4312 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),Z5255,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6001,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3333,(R Z7178 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z647,Z4568,Z647,Z647⟩,⟨Z1597,(R Z5376 u26 26),Z1597,Z1597⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,⟨Z3589,(R Z7384 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4811 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u51 Z2639 51),Z6889,(R u51 Z2639 51),(R u51 Z2639 51)⟩,⟨Z3818,(R Z7641 u116 116),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R (R Z7648 u28 28) u44 44),(R u1 Z5 1)⟩,⟨Z899,(R Z4824 u76 76),Z899,Z899⟩,⟨Z1825,Z5529,Z1825,Z1825⟩,⟨(R u51 Z2672 51),Z6894,(R u51 Z2672 51),(R u51 Z2672 51)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4042 u76 76),Z7790,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z4967,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z5687,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z7055,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4342,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5266,Z1372,Z1372⟩,⟨Z2145,Z6489,Z2145,Z2145⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z653 16),Z4584,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1603 u96 96),(R Z5390 u26 26),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2427 u43 43),Z6815,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3596,Z7494,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7710 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z998 84),(R Z4848 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1862,Z5584,Z1862,Z1862⟩,⟨Z2764,(R Z6922 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z289,Z4080,(R Z7821 u116 116),Z289⟩,⟨(R u71 Z1171 71),Z5005,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z5715,Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R Z7103 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z465 u26 26),Z4420,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u84 Z1422 84),(R Z5317 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2220 107),Z6731,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3390,(R Z7248 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z4712,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5415 u26 26),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2446 107),Z6838,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3661,Z7541,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R Z7743 u28 28),(R u1 Z44 1)⟩,⟨Z1032,(R Z4888 u76 76),Z1032,Z1032⟩,⟨Z1903,(R Z5616 u96 96),Z1903,Z1903⟩,⟨Z2854,Z6976,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),Z4212,(R Z7848 u116 116),(R u71 Z322 71)⟩,⟨(R Z1232 u96 96),(R Z5193 u26 26),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2061,Z5778,Z2061,Z2061⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z7133 u28 28) u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z531,(R Z4464 u96 96),Z531,Z531⟩,⟨(R u94 Z1481 94),(R (R Z5341 u26 26) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2240 107),Z6757,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3449,Z7277,Z3449,Z3449⟩⟩,⟨⟨(R u16 Z772 16),(R Z4750 u76 76),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1741,Z5446,Z1741,Z1741⟩,⟨(R u57 Z2524 57),Z6855,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3735,(R Z7588 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4000 u76 76) u96 96),(R (R Z7765 u28 28) u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z4939 u26 26) u96 96),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z5657,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2897,Z7017,Z2897,Z2897⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4282 u26 26),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u94 Z1320 94),Z5233,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2081,Z5850,Z2081,Z2081⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7156 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z621,Z4505,Z621,Z621⟩,⟨Z1560,(R Z5361 u26 26),Z1560,Z1560⟩,⟨(R (R Z2316 u46 46) u61 61),Z6793,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,(R Z7357 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4791 u26 26) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,Z5504,Z1761,Z1761⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6874 u44 44),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3775,(R Z7616 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7665 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),(R (R Z4832 u76 76) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,Z5540,Z1834,Z1834⟩,⟨Z2680,Z6898,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4056,(R Z7796 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4981 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5694,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7060,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4370 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z5276,Z1378,Z1378⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6621 u116 116),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3357,(R Z7211 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4640,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5397 u26 26),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z6819 u28 28),Z2431,Z2431⟩,⟨Z3613,(R Z7508 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7717,(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R Z4856 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1869 u116 116),(R Z5590 u96 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6926,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4100,(R Z7825 u116 116),Z296⟩,⟨Z1182,Z5034,Z1182,Z1182⟩,⟨Z2042,Z5740,Z2042,Z2042⟩,⟨(R u57 Z3031 57),Z7112,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z485,(R Z4426 u96 96),Z485,Z485⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5323 u26 26),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u107 Z2224 107),Z6739,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3417,(R (R Z7253 u28 28) u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),Z4730,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1713,Z5424,Z1713,Z1713⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6842 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3671,(R Z7550 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨Z1046,(R Z4899 u76 76),Z1046,Z1046⟩,⟨Z1919,(R Z5635 u96 96),Z1919,Z1919⟩,⟨Z2865,Z6983,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z327 71),Z4244,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),(R Z5198 u26 26),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,Z5786,Z2068,Z2068⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7141 u44 44),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),Z4473,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5346 u26 26) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u107 Z2271 107),Z6761,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3471,(R Z7292 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4771 u76 76) u96 96),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1749,Z5452,Z1749,Z1749⟩,⟨(R u121 Z2550 121),(R Z6859 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3750,(R (R Z7595 u28 28) u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4008 u76 76),Z7771,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z4944 u26 26),Z1088,Z1088⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7032 u44 44) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4292 u26 26),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1328,(R Z5240 u96 96),Z1328,Z1328⟩,⟨(R u57 Z2091 57),Z5860,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3263 u125 125),(R Z7163 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z631,Z4510,Z631,Z631⟩,⟨Z1578,(R Z5367 u26 26),Z1578,Z1578⟩,⟨Z2332,Z6799,Z2332,Z2332⟩,⟨Z3545,(R Z7366 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4796 u26 26) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R Z5509 u96 96),Z1765,Z1765⟩,⟨(R u51 Z2619 51),(R Z6880 u44 44),(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3782,Z7626,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,Z7672,(R u65 Z19 65)⟩,⟨Z917,(R (R Z4837 u76 76) u96 96),Z917,Z917⟩,⟨Z1846,Z5550,Z1846,Z1846⟩,⟨Z2735,Z6903,Z2735,Z2735⟩⟩,⟨⟨Z247,(R Z4060 u26 26),Z7802,Z247⟩,⟨(R u7 Z1148 7),(R Z4988 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),Z5702,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z7066 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4380,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z5300,Z1385,Z1385⟩,⟨Z2177,Z6717,Z2177,Z2177⟩,⟨Z3375,Z7229,Z3375,Z3375⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4668,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5402 u26 26),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,(R Z6825 u44 44),Z2435,Z2435⟩,⟨Z3620,Z7514,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R Z7734 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),(R Z4866 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,(R Z5595 u96 96),Z1885,Z1885⟩,⟨Z2827,Z6950,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z314 7),Z4120,(R Z7829 u44 44),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),Z5040,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,Z5750,Z2048,Z2048⟩,⟨(R u121 Z3048 121),Z7120,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4440 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1464,(R (R Z5327 u26 26) u96 96),Z1464,Z1464⟩,⟨(R u107 Z2232 107),(R Z6744 u44 44),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3427,Z7260,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R Z4736 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R Z5433 u96 96),Z1723,Z1723⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z6846 u28 28) u116 116),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3691,(R (R Z7562 u44 44) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u76 76),(R (R Z7755 u28 28) u44 44),(R u65 Z68 65)⟩,⟨Z1062,(R Z4921 u26 26),Z1062,Z1062⟩,⟨Z1923,(R Z5642 u96 96),Z1923,Z1923⟩,⟨(R Z2874 u115 115),(R Z6992 u28 28),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4262 u26 26) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5206 u26 26),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2073,Z5826,Z2073,Z2073⟩,⟨Z3231,Z7146,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z557 16),Z4482,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5351 u26 26) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2279,Z6767,Z2279,Z2279⟩,⟨Z3498,Z7323,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z783 16),(R Z4782 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1753,Z5466,Z1753,Z1753⟩,⟨Z2576,Z6863,Z2576,Z2576⟩,⟨Z3756,(R Z7601 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z163,(R Z4022 u76 76),Z7777,Z163⟩,⟨(R u94 Z1107 94),(R Z4949 u26 26),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5668,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7043 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4305 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1352,Z5248,Z1352,Z1352⟩,⟨(R u121 Z2115 121),Z5871,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,(R Z7169 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z641,Z4548,Z641,Z641⟩,⟨Z1592,(R Z5372 u26 26),Z1592,Z1592⟩,⟨(R (R Z2345 u110 110) u125 125),Z6807,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3550,Z7377,Z3550,Z3550⟩⟩,⟨⟨Z864,(R (R Z4800 u76 76) u96 96),Z864,Z864⟩,⟨(R u107 Z1796 107),(R Z5517 u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u51 Z2630 51),Z6885,(R u51 Z2630 51),(R u51 Z2630 51)⟩,⟨Z3803,(R Z7633 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7687 u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),(R Z4842 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1853,Z5574,Z1853,Z1853⟩,⟨(R (R Z2744 u54 54) u61 61),Z6910,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4070 u96 96),(R Z7810 u116 116),Z269⟩,⟨(R u71 Z1163 71),Z4995,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z5706,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7090,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z441,Z4400,Z441,Z441⟩,⟨Z1390,Z5312,Z1390,Z1390⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6721 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3384,(R Z7236 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4686,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1695 65),(R Z5407 u26 26),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2440 107),Z6831,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3645,(R Z7526 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7738 u28 28),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4883 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1898,(R Z5606 u96 96),Z1898,Z1898⟩,⟨(R u51 Z2832 51),Z6964,(R u51 Z2832 51),(R u51 Z2832 51)⟩⟩,⟨⟨(R u71 Z318 71),Z4200,(R Z7835 u116 116),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),Z5046,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2054,Z5773,Z2054,Z2054⟩,⟨Z3071,(R Z7126 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z514,(R Z4456 u96 96),Z514,Z514⟩,⟨(R u94 Z1474 94),(R Z5336 u26 26),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u107 Z2236 107),Z6751,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3443,Z7273,Z3443,Z3443⟩⟩,⟨⟨(R u16 Z761 16),(R Z4745 u76 76),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1731,(R Z5441 u96 96),Z1731,Z1731⟩,⟨(R u57 (R u51 Z2509 51) 57),Z6851,(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3710,Z7571,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,(R Z3992 u76 76),(R (R Z7761 u28 28) u116 116),Z87⟩,⟨Z1072,Z4935,Z1072,Z1072⟩,⟨Z1931,(R Z5652 u96 96),Z1931,Z1931⟩,⟨Z2878,Z7002,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),(R Z4268 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,Z5220,Z1282,Z1282⟩,⟨Z2077,Z5839,Z2077,Z2077⟩,⟨(R (R Z3235 u61 61) u64 64),Z7152,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z609,Z4492,Z609,Z609⟩,⟨Z1554,(R Z5356 u26 26),Z1554,Z1554⟩,⟨(R Z2294 u76 76),Z6773,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3505,(R Z7339 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4786 u26 26) u76 76) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,Z5493,Z1757,Z1757⟩,⟨(R Z2586 u54 54),(R Z6867 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3760,Z7612,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4034 u76 76),Z7786,(R u84 Z183 84)⟩,⟨(R u94 Z1116 94),(R Z4953 u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1981 7),Z5681,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2935 57),Z7048,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4316,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1364 u28 28),Z5256,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6021 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3335,Z7179,Z3335,Z3335⟩⟩,⟨⟨Z649,Z4576,Z649,Z649⟩,⟨Z1598,(R Z5378 u26 26),Z1598,Z1598⟩,⟨Z2403,Z6811,Z2403,Z2403⟩,⟨Z3591,(R Z7390 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z887 u20 20),(R Z4812 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,Z5524,Z1819,Z1819⟩,⟨(R u51 Z2667 51),Z6890,(R u51 Z2667 51),(R u51 Z2667 51)⟩,⟨Z3823,Z7642,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,Z7659,(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z4825 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1828,Z5530,Z1828,Z1828⟩,⟨(R u51 Z2674 51),Z6895,(R u51 Z2674 51),(R u51 Z2674 51)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4044 u76 76),(R Z7791 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z4977,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z5690,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7056,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4348,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5271,Z1373,Z1373⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6549 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3352,Z7206,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z654 16),Z4628,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1604 u96 96),(R Z5393 u26 26),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u107 Z2428 107),(R Z6816 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3609,(R Z7502 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7713,(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R Z4849 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1866,Z5586,Z1866,Z1866⟩,⟨(R (R Z2766 u118 118) u125 125),Z6923,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z291,Z4092,Z7822,Z291⟩,⟨(R u71 Z1172 71),Z5009,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,Z5730,Z2035,Z2035⟩,⟨(R u57 (R u51 Z3020 51) 57),(R Z7105 u116 116),(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨Z473,(R Z4421 u96 96),Z473,Z473⟩,⟨Z1424,(R Z5319 u26 26),Z1424,Z1424⟩,⟨(R u107 Z2221 107),Z6732,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3412,(R Z7250 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),Z4716,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5417 u26 26),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2451,(R Z6839 u28 28),Z2451,Z2451⟩,⟨Z3663,(R Z7544 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3895 u76 76),(R (R Z7744 u28 28) u44 44),(R u1 Z45 1)⟩,⟨Z1038,(R Z4891 u76 76),Z1038,Z1038⟩,⟨Z1905,(R Z5630 u96 96),Z1905,Z1905⟩,⟨Z2855,(R Z6978 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z324 71),Z4224,(R (R Z7849 u44 44) u116 116),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R Z5195 u26 26) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2062,Z5783,Z2062,Z2062⟩,⟨Z3107,(R (R Z7135 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u107 Z532 107),(R Z4466 u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1485,(R (R Z5342 u26 26) u96 96),Z1485,Z1485⟩,⟨(R u107 Z2241 107),Z6758,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3456,(R Z7285 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4768 u26 26) u76 76),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1743,Z5447,Z1743,Z1743⟩,⟨(R u121 Z2538 121),Z6856,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4002 u76 76),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z4940 u26 26),Z1077,Z1077⟩,⟨(R (R Z1950 u46 46) u54 54),Z5659,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7020 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4284 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨Z2082,Z5852,Z2082,Z2082⟩,⟨(R (R Z3259 u125 125) u128 128),Z7158,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4506,Z625,Z625⟩,⟨Z1563,(R Z5362 u26 26),Z1563,Z1563⟩,⟨(R (R Z2318 u46 46) u61 61),Z6794,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R (R Z7358 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4792 u26 26) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z5506,Z1762,Z1762⟩,⟨(R (R Z2611 u118 118) u122 122),Z6875,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3776,Z7617,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,Z7667,(R u1 Z14 1)⟩,⟨(R u84 Z906 84),(R (R Z4834 u76 76) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,Z5545,Z1837,Z1837⟩,⟨Z2683,(R Z6899 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4057 u26 26),Z7797,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4984 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5695,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7061,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4372 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5290,Z1379,Z1379⟩,⟨Z2164,Z6713,Z2164,Z2164⟩,⟨Z3359,Z7218,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z684 94),Z4644,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1659,(R Z5399 u26 26),Z1659,Z1659⟩,⟨(R u107 Z2432 107),Z6820,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3614,(R Z7510 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7725 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),(R Z4857 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1870 u116 116),(R Z5591 u96 96),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2771 u125 125),(R Z6928 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z297,Z4108,Z7826,Z297⟩,⟨Z1191,Z5036,Z1191,Z1191⟩,⟨Z2044,Z5741,Z2044,Z2044⟩,⟨(R u57 (R u51 Z3033 51) 57),(R Z7114 u44 44),(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨Z486,(R Z4428 u96 96),Z486,Z486⟩,⟨Z1447,(R Z5324 u26 26),Z1447,Z1447⟩,⟨(R u107 Z2225 107),Z6741,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3422,(R Z7254 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),Z4732,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1717,Z5425,Z1717,Z1717⟩,⟨Z2485,(R Z6843 u28 28),Z2485,Z2485⟩,⟨Z3675,(R Z7557 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3974 u76 76),(R (R Z7750 u28 28) u44 44),(R u65 Z65 65)⟩,⟨Z1049,(R Z4901 u76 76),Z1049,Z1049⟩,⟨Z1920,(R Z5636 u96 96),Z1920,Z1920⟩,⟨Z2866,(R Z6988 u44 44),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z328 71),Z4246,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R Z5201 u26 26),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z5787,Z2070,Z2070⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7142,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u16 Z547 16),Z4474,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5348 u26 26) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u107 Z2273 107),(R Z6762 u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3472,Z7312,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z778 16),(R Z4777 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1750,Z5453,Z1750,Z1750⟩,⟨(R u121 Z2551 121),Z6860,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3752,Z7597,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u76 76),(R Z7772 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4945 u26 26),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,Z5664,Z1963,Z1963⟩,⟨Z2914,Z7037,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z344 7),(R Z4298 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1331 94),(R Z5245 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 Z2093 57),Z5861,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3319,(R Z7165 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z632,Z4512,Z632,Z632⟩,⟨Z1579,(R Z5369 u26 26),Z1579,Z1579⟩,⟨Z2336,(R Z6802 u44 44),Z2336,Z2336⟩,⟨Z3546,Z7370,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4797 u26 26) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u51 Z1771 51),(R Z5511 u96 96),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 Z2620 51),(R Z6881 u116 116),(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3787,(R (R Z7628 u44 44) u116 116),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7673,(R u65 Z20 65)⟩,⟨Z928,(R Z4838 u76 76),Z928,Z928⟩,⟨Z1848,Z5564,Z1848,Z1848⟩,⟨(R (R Z2740 u54 54) u61 61),Z6905,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z265,Z4064,Z7803,Z265⟩,⟨(R u7 Z1149 7),(R Z4989 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z5703,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z7083,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5301,Z1386,Z1386⟩,⟨(R (R Z2183 u110 110) u122 122),Z6718,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3376,Z7230,Z3376,Z3376⟩⟩,⟨⟨Z705,Z4670,Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z5404 u26 26),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2437,Z6826,Z2437,Z2437⟩,⟨Z3632,(R Z7518 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R Z7735 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),(R Z4867 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,(R Z5596 u96 96),Z1893,Z1893⟩,⟨Z2828,(R Z6955 u44 44),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),(R Z4190 u26 26),(R Z7830 u116 116),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),Z5041,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2050,Z5752,Z2050,Z2050⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7121,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4442 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5328 u26 26),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2233 107),Z6745,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3428,(R Z7263 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R Z4739 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z5436 u96 96),Z1724,Z1724⟩,⟨(R (R Z2505 u80 80) u128 128),Z6848,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3696,(R Z7568 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3986 u26 26) u76 76),(R (R Z7757 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1064,(R Z4924 u96 96),Z1064,Z1064⟩,⟨Z1924,(R Z5648 u96 96),Z1924,Z1924⟩,⟨Z2875,(R Z6994 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4264 u26 26) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5208,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,Z5833,Z2074,Z2074⟩,⟨(R (R Z3232 u61 61) u64 64),Z7147,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5352 u26 26),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2280,Z6770,Z2280,Z2280⟩,⟨Z3500,Z7325,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z4783 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,Z5470,Z1754,Z1754⟩,⟨(R Z2581 u54 54),Z6864,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3757,(R Z7603 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4024 u76 76),(R Z7778 u44 44),(R Z164 u20 20)⟩,⟨(R u94 Z1110 94),(R Z4950 u26 26),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5669,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7044,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4306 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,Z5250,Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z5872,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7170 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z644,Z4562,Z644,Z644⟩,⟨Z1594,(R Z5374 u26 26),Z1594,Z1594⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6808 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3574,Z7378,Z3574,Z3574⟩⟩,⟨⟨Z871,(R Z4803 u76 76),Z871,Z871⟩,⟨(R u107 Z1802 107),(R Z5519 u96 96),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u51 Z2632 51),Z6887,(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3805,Z7634,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7692 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),(R Z4843 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1855,Z5575,Z1855,Z1855⟩,⟨Z2757,(R Z6915 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z270,(R Z4072 u96 96),(R (R Z7813 u44 44) u116 116),Z270⟩,⟨(R u71 Z1165 71),Z4996,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z5707,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7091 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z447,Z4408,Z447,Z447⟩,⟨Z1391,(R Z5313 u26 26),Z1391,Z1391⟩,⟨(R u107 Z2216 107),Z6724,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3385,Z7240,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4688,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1698 65),(R Z5412 u26 26),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,Z6832,Z2441,Z2441⟩,⟨Z3647,Z7531,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R (R Z7739 u28 28) u116 116),(R u1 Z41 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4885 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1899,(R Z5611 u96 96),Z1899,Z1899⟩,⟨(R u51 Z2836 51),(R Z6972 u28 28),(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4204 u96 96),(R (R Z7838 u44 44) u116 116),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),Z5052,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2055,Z5775,Z2055,Z2055⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7128 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4458 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u94 Z1475 94),(R Z5338 u26 26),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2237 107),Z6752,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3445,(R Z7274 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u16 Z764 16),(R Z4747 u76 76),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1735,(R Z5442 u96 96),Z1735,Z1735⟩,⟨(R u57 Z2512 57),(R Z6852 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,Z7572,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R Z3994 u76 76),(R Z7762 u28 28),Z88⟩,⟨Z1073,Z4936,Z1073,Z1073⟩,⟨Z1937,Z5653,Z1937,Z1937⟩,⟨Z2884,Z7009,Z2884,Z2884⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4272 u26 26),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u94 Z1315 94),Z5221,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2078,Z5841,Z2078,Z2078⟩,⟨Z3254,Z7153,Z3254,Z3254⟩⟩,⟨⟨Z615,Z4498,Z615,Z615⟩,⟨Z1556,(R Z5357 u26 26),Z1556,Z1556⟩,⟨Z2295,Z6774,Z2295,Z2295⟩,⟨Z3517,(R Z7349 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4787 u26 26) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,Z5496,Z1758,Z1758⟩,⟨Z2596,Z6868,Z2596,Z2596⟩,⟨Z3761,Z7613,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4036 u76 76),(R Z7787 u44 44),(R u84 Z186 84)⟩,⟨(R u94 Z1119 94),Z4964,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1984 7),Z5683,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2936 57),(R Z7049 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z387,(R Z4318 u96 96),Z387,Z387⟩,⟨Z1368,Z5258,Z1368,Z1368⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6029,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3337,Z7181,Z3337,Z3337⟩⟩,⟨⟨Z650,Z4578,Z650,Z650⟩,⟨(R Z1600 u96 96),(R Z5379 u26 26),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2404,Z6812,Z2404,Z2404⟩,⟨Z3593,(R (R Z7393 u44 44) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4813 u76 76) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,Z5525,Z1821,Z1821⟩,⟨(R u51 Z2668 51),(R Z6891 u28 28),(R u51 Z2668 51),(R u51 Z2668 51)⟩,⟨Z3824,(R Z7645 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,Z7660,(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R (R Z4826 u76 76) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,Z5531,Z1830,Z1830⟩,⟨Z2677,Z6896,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4046 u76 76),(R (R Z7792 u44 44) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z4978,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5691,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z7058 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4364,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z5274,Z1375,Z1375⟩,⟨(R (R Z2159 u44 44) u46 46),Z6581,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3353,Z7207,Z3353,Z3353⟩⟩,⟨⟨Z657,Z4636,Z657,Z657⟩,⟨Z1605,(R Z5395 u26 26),Z1605,Z1605⟩,⟨Z2429,Z6817,Z2429,Z2429⟩,⟨Z3610,Z7503,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7714 u44 44),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),(R Z4852 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1867 u116 116),(R Z5587 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6924,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4094,(R Z7823 u44 44),Z294⟩,⟨(R u71 Z1174 71),Z5010,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2036,Z5736,Z2036,Z2036⟩,⟨(R u57 Z3022 57),Z7107,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z476,(R Z4422 u96 96),Z476,Z476⟩,⟨(R u84 Z1429 84),(R Z5320 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2222 107),Z6735,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3413,(R Z7251 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),Z4722,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z5419,Z1706,Z1706⟩,⟨Z2454,(R Z6840 u28 28),Z2454,Z2454⟩,⟨Z3665,Z7547,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R (R Z7746 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z1041,(R Z4892 u76 76),Z1041,Z1041⟩,⟨Z1911,(R Z5632 u96 96),Z1911,Z1911⟩,⟨Z2859,(R Z6980 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z325 71),Z4226,(R (R Z7851 u44 44) u116 116),(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),(R Z5196 u26 26),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2064,Z5784,Z2064,Z2064⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7138,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4468 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1487,(R (R Z5344 u26 26) u96 96),Z1487,Z1487⟩,⟨(R u107 Z2269 107),Z6759,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3469,(R (R Z7288 u44 44) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z775 16),(R Z4769 u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1744,Z5448,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z6857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3738,(R Z7592 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4004 u76 76),(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z4941 u26 26),Z1079,Z1079⟩,⟨Z1951,Z5660,Z1951,Z1951⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7025 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4286 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1325 94),(R Z5235 u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7159 u44 44),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z626,Z4507,Z626,Z626⟩,⟨Z1566,(R Z5363 u26 26),Z1566,Z1566⟩,⟨(R (R Z2319 u46 46) u61 61),Z6795,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3527,Z7363,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4793 u26 26) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5507,Z1763,Z1763⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6876 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3778,Z7622,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z7668,(R u1 Z15 1)⟩,⟨Z910,(R (R Z4835 u76 76) u96 96),Z910,Z910⟩,⟨(R Z1844 u44 44),Z5548,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2692 u20 20),Z6900,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4058 u26 26),Z7798,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4985 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z5696,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7062,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4374,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5292,Z1381,Z1381⟩,⟨Z2166,Z6714,Z2166,Z2166⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩,⟨⟨(R u94 Z686 94),Z4650,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1663 1),(R Z5400 u26 26),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2433 107),Z6822,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3615,(R Z7512 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R (R Z7728 u44 44) u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),(R Z4861 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R Z5592 u96 96),Z1871,Z1871⟩,⟨Z2825,(R Z6930 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z298,Z4112,(R Z7827 u44 44),Z298⟩,⟨Z1197,Z5038,Z1197,Z1197⟩,⟨Z2046,Z5742,Z2046,Z2046⟩,⟨(R u121 Z3045 121),(R Z7116 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4430 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1459,(R Z5325 u26 26),Z1459,Z1459⟩,⟨(R u107 Z2226 107),Z6742,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3424,(R (R Z7255 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z4734 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1718,Z5429,Z1718,Z1718⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6844 u28 28) u44 44),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3677,(R Z7559 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),(R (R Z7752 u28 28) u116 116),(R u65 Z66 65)⟩,⟨Z1058,(R Z4902 u76 76),Z1058,Z1058⟩,⟨Z1921,(R Z5637 u96 96),Z1921,Z1921⟩,⟨(R Z2872 u115 115),(R Z6990 u116 116),(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u71 Z329 71),Z4248,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),(R Z5202 u26 26),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,Z5788,Z2071,Z2071⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7143 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,Z4475,Z548,Z548⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5349 u26 26) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u107 Z2274 107),Z6765,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3489,Z7313,Z3489,Z3489⟩⟩,⟨⟨(R u16 Z779 16),(R Z4778 u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1751,Z5458,Z1751,Z1751⟩,⟨(R Z2556 u115 115),(R Z6861 u116 116),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3753,Z7598,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z141,(R Z4018 u76 76),(R Z7774 u116 116),Z141⟩,⟨Z1103,(R Z4946 u26 26),Z1103,Z1103⟩,⟨(R (R Z1971 u110 110) u118 118),Z5665,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7040,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4300 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1338 u122 122),(R Z5246 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2100 57),Z5862,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,Z7166,Z3321,Z3321⟩⟩,⟨⟨Z635,Z4532,Z635,Z635⟩,⟨Z1590,(R Z5370 u26 26),Z1590,Z1590⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6804 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3547,Z7372,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4798 u26 26) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),(R Z5514 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u51 Z2621 51),(R Z6883 u116 116),(R u51 Z2621 51),(R u51 Z2621 51)⟩,⟨Z3794,(R Z7630 u116 116),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7676 u116 116),(R u65 Z21 65)⟩,⟨(R u51 Z935 51),(R Z4839 u76 76),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1849,Z5566,Z1849,Z1849⟩,⟨(R (R Z2741 u54 54) u61 61),Z6906,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z267,Z4065,(R Z7806 u116 116),Z267⟩,⟨(R u71 Z1158 71),(R Z4990 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z5704,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7084,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4394,Z436,Z436⟩,⟨Z1388,Z5308,Z1388,Z1388⟩,⟨(R (R Z2185 u110 110) u122 122),Z6719,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3378,Z7231,Z3378,Z3378⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4682,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1692 65),(R Z5405 u26 26),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2438 107),(R Z6827 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3641,(R Z7520 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R Z7736 u28 28),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4877 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1894,(R Z5597 u96 96),Z1894,Z1894⟩,⟨(R u51 Z2830 51),(R Z6957 u116 116),(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4192 u26 26),Z7831,(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),Z5044,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2052,Z5768,Z2052,Z2052⟩,⟨(R u121 Z3057 121),Z7123,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z491,(R Z4446 u96 96),Z491,Z491⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5330 u26 26),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2234 107),(R Z6746 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3430,Z7265,Z3430,Z3430⟩⟩,⟨⟨(R Z754 u80 80),(R Z4741 u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1726,(R Z5437 u96 96),Z1726,Z1726⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6849,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3707,Z7569,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3988 u26 26) u76 76),(R (R Z7759 u28 28) u44 44),(R u65 Z70 65)⟩,⟨Z1067,Z4925,Z1067,Z1067⟩,⟨Z1925,(R Z5649 u96 96),Z1925,Z1925⟩,⟨(R Z2876 u115 115),(R Z6996 u28 28),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4265 u26 26),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z5209 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2075,Z5835,Z2075,Z2075⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7148 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z602,Z4488,Z602,Z602⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5353 u26 26),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2282,Z6771,Z2282,Z2282⟩,⟨Z3501,(R Z7328 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4784 u26 26) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5472,Z1755,Z1755⟩,⟨(R Z2582 u54 54),(R Z6865 u44 44),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3758,Z7605,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4026 u76 76),(R Z7780 u116 116),(R Z166 u20 20)⟩,⟨(R u94 Z1113 94),(R Z4951 u26 26),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5670,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7046,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4308 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1359,Z5252,Z1359,Z1359⟩,⟨(R u121 Z2119 121),Z5977,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,(R Z7172 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z646,Z4566,Z646,Z646⟩,⟨Z1595,(R Z5375 u26 26),Z1595,Z1595⟩,⟨(R Z2347 u125 125),Z6809,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3579,(R Z7379 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z883,(R Z4807 u76 76),Z883,Z883⟩,⟨(R Z1814 u115 115),Z5521,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u51 Z2633 51),Z6888,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3806,(R Z7639 u44 44),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,Z7705,(R u65 Z26 65)⟩,⟨(R Z969 u115 115),(R Z4846 u76 76),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1857,Z5576,Z1857,Z1857⟩,⟨Z2758,Z6919,Z2758,Z2758⟩⟩,⟨⟨Z286,Z4074,(R Z7815 u116 116),Z286⟩,⟨(R u71 Z1167 71),Z4999,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z5711,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7100,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z453,Z4412,Z453,Z453⟩,⟨Z1392,(R (R Z5314 u26 26) u96 96),Z1392,Z1392⟩,⟨(R u107 Z2217 107),(R Z6727 u44 44),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3386,Z7241,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4690,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5413 u26 26),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,(R Z6835 u44 44),Z2443,Z2443⟩,⟨Z3651,Z7532,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R Z7740 u28 28),(R u1 Z42 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4886 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1900,(R Z5614 u96 96),Z1900,Z1900⟩,⟨Z2849,Z6973,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z320 71),Z4206,(R (R Z7844 u44 44) u116 116),(R u71 Z320 71)⟩,⟨Z1224,Z5054,Z1224,Z1224⟩,⟨Z2058,Z5776,Z2058,Z2058⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7130 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4460 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u94 Z1476 94),(R Z5339 u26 26),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2238 107),(R Z6754 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩,⟨⟨(R u16 Z770 16),(R Z4748 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1739,Z5443,Z1739,Z1739⟩,⟨(R u57 (R u51 Z2518 51) 57),Z6853,(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3713,Z7577,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3996 u76 76),(R (R Z7763 u28 28) u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1074,(R Z4937 u26 26),Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),Z5655,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2885,Z7011,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),(R Z4274 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1317,(R Z5222 u96 96),Z1317,Z1317⟩,⟨Z2079,Z5842,Z2079,Z2079⟩,⟨Z3255,(R Z7154 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨Z1557,(R Z5359 u26 26),Z1557,Z1557⟩,⟨Z2310,(R Z6775 u44 44),Z2310,Z2310⟩,⟨Z3519,(R Z7353 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4788 u26 26) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z5497,Z1759,Z1759⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6869,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3762,(R Z7614 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4038 u76 76),Z7788,(R Z189 u76 76)⟩,⟨(R Z1125 u118 118),Z4965,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),Z5684,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z7050,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4320 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,Z5260,Z1369,Z1369⟩,⟨(R u121 Z2126 121),(R Z6277 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z7184 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z651,Z4580,Z651,Z651⟩,⟨(R Z1601 u96 96),(R Z5380 u26 26),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2423 u43 43),Z6813,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3594,(R Z7394 u44 44),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z894 84),(R Z4820 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R u51 Z2669 51),Z6892,(R u51 Z2669 51),(R u51 Z2669 51)⟩,⟨Z3825,(R Z7646 u28 28),Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33759 ok33759)
