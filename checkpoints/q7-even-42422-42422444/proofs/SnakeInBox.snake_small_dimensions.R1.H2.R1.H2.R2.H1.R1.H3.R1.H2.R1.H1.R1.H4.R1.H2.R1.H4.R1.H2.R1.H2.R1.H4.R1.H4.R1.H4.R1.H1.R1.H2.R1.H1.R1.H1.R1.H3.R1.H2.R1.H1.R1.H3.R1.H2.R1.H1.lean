import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s35323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 9150620974244193681436) (lf 14966841503) (lf 14966841503)) (node (lf 7047159817) (lf 136354877866086) (lf 7047159817) (lf 7047159817)) (node (lf 925801) (lf 8191246156226359771144) (lf 925801) (lf 925801))) (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 100067638165556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 131955422757008) (lf 1130507970141470742) (lf 131955422757008) (lf 131955422757008)) (node (lf 16175177961) (lf 6125012668180596998164) (lf 16175177961) (lf 16175177961))) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (node (lf 65425170161687) (lf 8265105215404137693238) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769431) (lf 1130511271360757822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3219847) (lf 8560036932408750424090) (lf 3219847) (lf 3219847))) (node (node (lf 5972893705) (lf 117657945423896) (lf 5972893705) (lf 5972893705)) (node (lf 11732412989545260630046) (lf 1053954470105006156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709958062288) (lf 7010438362724686807048) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408201) (lf 8560262121186212380714) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597573) (lf 1116976279800709144) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 8264961094718503436332) (lf 12013838499) (lf 12013838499)) (node (lf 128656552321162) (lf 1130493675550572552) (lf 128656552321162) (lf 128656552321162)) (node (lf 109412288167125515646877738) (lf 5534689831825006821388) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112710479126669) (lf 12886007872) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 918833286070501428) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486509076) (lf 1130514567479771162) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 7969885233938512265236) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190661) (lf 7822194189957278826520) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421721) (lf 8633941019886220738618) (lf 3691421721) (lf 3691421721)) (node (lf 119311441764505) (lf 1130522267014070342) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260687) (lf 1071984262045827104) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 6862963500321660567580) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 8855401042256591503444) (lf 5033746499) (lf 5033746499)) (node (lf 15906709701) (lf 738665108095631368) (lf 15906709701) (lf 15906709701)) (node (lf 3539285) (lf 8560199086184591867974) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 1035922481624170540) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8633995055385167888428) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323589) (lf 76974068596748) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177963) (lf 7453160222693544607756) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302673) (lf 14228217940) (lf 1302673) (lf 1302673)) (node (lf 16107700396) (lf 1080962874132348980) (lf 16107700396) (lf 16107700396)) (node (lf 52232641470535) (lf 138003608223776) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 6272640665065582018582) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517438318590189256710) (lf 98966247473176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991257) (lf 8634112156672061128762) (lf 991257) (lf 991257)) (node (lf 12765696389844703002650) (lf 1130525566756962392) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326235) (lf 8781587017975575740452) (lf 3326235) (lf 3326235))) (node (node (lf 33537319477275) (lf 7527091322972686172188) (lf 33537319477275) (lf 33537319477275)) (node (lf 14295867589) (lf 136353669906516) (lf 14295867589) (lf 14295867589)) (node (lf 108203214755541699262988326) (lf 7969732104954111623176) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473761) (lf 8191327260602071187536) (lf 3473761) (lf 3473761)))) (node (node (node (lf 319495) (lf 1116991672963498036) (lf 319495) (lf 319495)) (node (lf 319497) (lf 123156845821996) (lf 319497) (lf 319497)) (node (lf 7449731147) (lf 1130493676355878932) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 7231871351402665394188) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1712273) (lf 1035951068658057312) (lf 1712273) (lf 1712273)) (node (lf 4094074901) (lf 8486340043499488362550) (lf 4094074901) (lf 4094074901)) (node (lf 122609976631447) (lf 1130512369261789222) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712007896) (lf 7969930271034297679894) (lf 16712007896) (lf 16712007896))) (node (node (lf 18143619768341) (lf 105563317338136) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094124085) (lf 1116998268757950528) (lf 4094124085) (lf 4094124085)) (node (lf 15034212510) (lf 8559919828922833928200) (lf 15034212510) (lf 15034212510)) (node (lf 3391797) (lf 8560181054193896308774) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 8855355975473992138780) (lf 1302559) (lf 1302559)) (node (lf 4765294601) (lf 1053968763756265562) (lf 4765294601) (lf 4765294601)) (node (lf 131407143297191) (lf 8560054936911655288840) (lf 131407143297191) (lf 131407143297191)) (lf 3473779)))) (node (node (node (node (lf 548871) (lf 810731504870522904) (lf 548871) (lf 548871)) (node (lf 53330676293661) (lf 128653330300956) (lf 53330676293661) (lf 53330676293661)) (node (lf 50033081294923) (lf 136355548954736) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 7969903241739952013320) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155211) (lf 954865384644313146) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 9150422829054728552500) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107603027) (lf 1130517865746268182) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 738671705165398036) (lf 974965) (lf 974965))) (node (node (lf 46732801187861) (lf 6862891440528599253016) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 1080963973643976758) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 1130522266477199422) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 8781532969282489057306) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 8634085116382599184408) (lf 119307280490633) (lf 119307280490633)) (node (lf 864796144299327646) (lf 9150593979034708475980) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925347) (lf 7674521149379438624776) (lf 1925347) (lf 1925347)) (node (lf 3260747) (lf 7674737355146901635140) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597575) (lf 837755301926486044) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 8633913990591875072044) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 6124985642184786214924) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 1053954472319729740) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 9150503893848021368884) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 1130525562596212762) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 8191327227616722354196) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 8855211858086892765208) (lf 117108525670533) (lf 117108525670533)) (node (lf 450585) (lf 112162668904506) (lf 450585) (lf 450585)) (node (lf 136904298930389) (lf 1130517869235929162) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227925) (lf 7674593222366639472676) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 9150359765465805717532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 14227816532) (lf 15235326147) (lf 15235326147)) (node (lf 129757943185604) (lf 891787497707929608) (lf 129757943185604) (lf 129757943185604)) (node (lf 3473751) (lf 8560226107782356140102) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10000343173) (lf 11543830572) (lf 10000343173) (lf 10000343173)) (node (lf 3691372583) (lf 7896161321232462676012) (lf 3691372583) (lf 3691372583)) (node (lf 8707854109071898132676) (lf 1130496974353940492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974509) (lf 6125012663782550487052) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 1008923973604081750) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1130496975964553252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 7969741119849947774998) (lf 16712130743) (lf 16712130743))) (node (node (lf 118207768879251) (lf 9150404799263056248856) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576115739) (lf 131953878499386) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101304989) (lf 1130534363252768862) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 7969759143044550311974) (lf 3244321) (lf 3244321))) (node (node (lf 33537319477269) (lf 100066027552796) (lf 33537319477269) (lf 33537319477269)) (node (lf 954875284410613892) (lf 8634085150467459645526) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 7010510420318724866056) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 8781695128555888640080) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 837769595577647158) (lf 1368199) (lf 1368199)) (node (lf 860197) (lf 128654404042796) (lf 860197) (lf 860197)) (node (lf 1712209) (lf 1130511268542185492) (lf 1712209) (lf 1712209)) (node (lf 16108085478) (lf 7453250294686092181516) (lf 16108085478) (lf 16108085478))) (node (node (lf 1812127763) (lf 15033524320) (lf 1812127763) (lf 1812127763)) (node (lf 12148162724) (lf 8265006136212335362102) (lf 12148162724) (lf 12148162724)) (node (lf 9076798002144061571270) (lf 1130525563401519142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 747682203089240090) (lf 1007675) (lf 1007675))) (node (node (lf 2214797335) (lf 8855355973274968883224) (lf 2214797335) (lf 2214797335)) (node (lf 4362575917) (lf 9150620994035402981440) (lf 4362575917) (lf 4362575917)) (node (lf 53332690018337) (lf 666607513789169672) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 8191291208715307974694) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 954848888949997596) (lf 6375612447) (lf 6375612447)) (node (lf 7047159879) (lf 16107044954) (lf 7047159879) (lf 7047159879)) (node (lf 8781695141208057757862) (lf 7674701293364533772296) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 864774700667502616) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 7527082324569524437036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 138002266234954) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084363) (lf 8560226073697495678984) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1155085) (lf 1053944574500093959) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 7896071253637961613364) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 1130534358420930582) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 936830091722489876) (lf 974931) (lf 974931))) (node (node (lf 99516071190675) (lf 8486204919017992585240) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 123157516910646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385241) (lf 1130512371275055172) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 882796790993436704) (lf 3383707) (lf 3383707))) (node (node (lf 972861642219094152) (lf 126454038577176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015844192414) (lf 8855491109851092566092) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007363) (lf 8781325793804024987656) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 7969903274725300846660) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 1035913685531148316) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 1130522262853320712) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224435015574619766954) (lf 7305577262904345001996) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7527046286980976582794) (lf 13691347020) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 8855392017465150701620) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 137999849668640) (lf 121510330671253) (lf 121510330671253)) (node (lf 991349) (lf 747680004065984534) (lf 991349) (lf 991349))) (node (node (lf 7822122132367603810436) (lf 7084360455804573614104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362510361) (lf 8265105217603160948794) (lf 4362510361) (lf 4362510361)) (node (lf 1117015867454570708) (lf 1130534361910591562) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277079) (lf 8781397866791225835556) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 7084360458003596869660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 123159530176596) (lf 14161633475) (lf 14161633475)) (node (lf 129757942939812) (lf 1044909887320227848) (lf 129757942939812) (lf 129757942939812)) (node (lf 3473755) (lf 8560289158177139441734) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 918833289358835764) (lf 11074117765) (lf 11074117765)) (node (lf 100066766635142) (lf 963864884297777196) (lf 100066766635142) (lf 100066766635142)) (node (lf 8707854107422429315212) (lf 1130514566540247052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 7969687071156861091852) (lf 1941677) (lf 1941677))) (node (node (lf 2214731785) (lf 14362402902) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 9150639001836842729524) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1130514568150859812) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117028512710705334) (lf 8560145016600784257046) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782145171) (lf 8633913979596758794264) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 112163071557696) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008927826794610844) (lf 5682227753418909384712) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260711) (lf 7305793449980110340134) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230805) (lf 8855274910680699322396) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023044291) (lf 126458199326806) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 7674593206973476683784) (lf 135805324288199) (lf 135805324288199)) (lf 3309935))) (node (node (node (lf 139273) (lf 954863185621057590) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 7527091336166825705524) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 1130517865612050452) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792662171752) (lf 8781559983183671934988) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7822338321638029361206) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1130511270018580522) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 892989) (lf 972862187813208090) (lf 892989) (lf 892989))) (node (node (lf 5972893719) (lf 8265096191712208519192) (lf 5972893719) (lf 5972893719)) (node (lf 4094009373) (lf 131954281152576) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315872) (lf 7674512142180183867400) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309887) (lf 8560262118987189125158) (lf 3309887) (lf 3309887))) (node (node (lf 4228112407) (lf 963856088204754972) (lf 4228112407) (lf 4228112407)) (node (lf 7047094341) (lf 9150639026026098540640) (lf 7047094341) (lf 7047094341)) (node (lf 1908841) (lf 7453367386077380771848) (lf 1908841) (lf 1908841)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 1008889888743620632) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 9150395803058917769260) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 1130484879457419272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801067) (lf 8781623031379431981064) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 80999653353768227677749252) (lf 1116994971498381370) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532865973856010252) (lf 8855301945472603127860) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1744981) (lf 1130496975293464602) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 7305793440084505690132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136283283) (lf 85772107743256) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 128655075131446) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769369) (lf 1130525565414785092) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 891820483057057824) (lf 3260685) (lf 3260685))) (node (node (lf 50029859676187) (lf 9150666008041444212760) (lf 50029859676187) (lf 50029859676187)) (node (lf 1581246) (lf 131955086458956) (lf 1581246) (lf 1581246)) (node (lf 15638225093) (lf 7305604282303086018568) (lf 15638225093) (lf 15638225093)) (node (lf 3391829) (lf 8560262135479863541828) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 7822338316140471222316) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082829) (lf 1130484879725854732) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742765) (lf 8191020978444014092300) (lf 7315742765) (lf 7315742765))) (node (node (lf 647215) (lf 1008922874092453972) (lf 647215) (lf 647215)) (node (lf 16174817453) (lf 8265105214304626065460) (lf 16174817453) (lf 16174817453)) (node (lf 990909030104334484) (lf 138001997414432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 972859988789952534) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957885309060) (lf 8486313005409049673752) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120606745) (lf 1116994970223067194) (lf 8120606745) (lf 8120606745)) (node (lf 1117015867454554264) (lf 1044949471014486096) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195163) (lf 7969885242734605287460) (lf 3195163) (lf 3195163))) (node (node (lf 837756402512576650) (lf 8855247889082935050268) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5704884293) (lf 9150639019429028773972) (lf 5704884293) (lf 5704884293)) (node (lf 57731273252903) (lf 7231862342004387381256) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342687) (lf 8191291228506517274698) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221798021) (lf 1008905281906409524) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1116987273641672748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 1130534357749841932) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929871) (lf 891789696731185164) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187981) (lf 128652189450330) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 136351522422836) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 1130534359360454692) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 7674737329858134196246) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7896026202252887867526) (lf 8265006119719660945432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004372998013082) (lf 116561118134336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12913153249393756454942) (lf 7231754255613330292744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 7453376409769309945894) (lf 3195179) (lf 3195179))) (node (node (lf 120956816408724) (lf 105563585773596) (lf 120956816408724) (lf 120956816408724)) (node (lf 1035945575395639430) (lf 136353804124246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526567) (lf 8781397851398063046664) (lf 131407143526567) (lf 131407143526567)) (lf 3457393))) (node (node (node (lf 79174032212100) (lf 1035927978913873974) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438747488291) (lf 8264961099116549947444) (lf 32438747488291) (lf 32438747488291)) (node (lf 132505178579089) (lf 137998775877654) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 6124994653782087483412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 1117021359777448042) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 112162400469046) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 1130522265135022122) (lf 5973401685) (lf 5973401685)) (node (lf 1941725) (lf 7231871359099246788634) (lf 1941725) (lf 1941725))) (node (node (lf 5972893717) (lf 116558433779736) (lf 5972893717) (lf 5972893717)) (node (lf 35738356211759) (lf 9150539935839179931724) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025179345) (lf 5682272789415183171592) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211591) (lf 7453367404769078444074) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 1116978477548650524) (lf 12819095707) (lf 12819095707)) (node (lf 7046995977) (lf 136354475212896) (lf 7046995977) (lf 7046995977)) (node (lf 8121032807) (lf 8560172030501967134728) (lf 8121032807) (lf 8121032807)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 102263909990407) (lf 155653) (lf 155653)) (node (lf 999903581552459926) (lf 126454307012636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12101532535098593296452) (lf 9150666053121420951658) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 991337) (lf 8560181037701221892104) (lf 991337) (lf 991337))) (node (node (lf 221195) (lf 1116992772475125814) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 7084387492795500675124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429430928) (lf 1130511268676403222) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175177937) (lf 7231817312605183361044) (lf 16175177937) (lf 16175177937))) (node (node (lf 29139004497941) (lf 16644137080) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 117659958689846) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348761) (lf 1130512370872401982) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227907) (lf 7231889373497756303386) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 1080947480969560088) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691405495) (lf 1117004865827717196) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709823844560) (lf 7231799291609604079624) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457353) (lf 7674737351848366751806) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138823) (lf 10201653272) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 8633895976193365557292) (lf 15235063971) (lf 15235063971)) (node (lf 1053954476615417994) (lf 1130494775062216712) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411962059) (lf 5682263784414951669772) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 112159514902604) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185293) (lf 8265060178308352278580) (lf 11611185293) (lf 11611185293)) (node (lf 119311307530437) (lf 1130517866014703642) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 8560181044298291658772) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235077) (lf 7895981166252251250712) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120623157) (lf 105565599039546) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930391) (lf 1130525565549002822) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293455) (lf 6272640672762163413028) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 7895981168451274506268) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 9150548947436481200212) (lf 13356277955) (lf 13356277955)) (node (lf 15906709669) (lf 747672307484590088) (lf 15906709669) (lf 15906709669)) (node (lf 3359063) (lf 8781560015069509140550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 1053936880133685292) (lf 2483134469) (lf 2483134469)) (node (lf 810742502000967812) (lf 8855355984270085161004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724033677) (lf 137998104789004) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941739) (lf 7674521151578461880332) (lf 1941739) (lf 1941739))) (node (node (lf 1302667) (lf 117657073041494) (lf 1302667) (lf 1302667)) (node (lf 16107536528) (lf 1116991671688183860) (lf 16107536528) (lf 16107536528)) (node (lf 47834326425623) (lf 138004279394336) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 7231871356900223533078) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279848181766) (lf 7084369463003828371480) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11511308769138041061400) (lf 126456320278586) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 12765696388194831515674) (lf 1044953869060997208) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490077) (lf 8191327236412815376420) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 819740900128636956) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 1053959967663145046) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118569510) (lf 8191093033839028895752) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490145) (lf 8560262142076933308496) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (node (lf 860199) (lf 126455380754476) (lf 860199) (lf 860199)) (node (lf 6375989319) (lf 1130494775867523092) (lf 6375989319) (lf 6375989319)) (node (lf 131957436268774) (lf 7674593209172499939340) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1204243) (lf 1080987064931844192) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 8633913996089433210934) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 1130514568285077542) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 8191291199919214952470) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 7896125281440327368728) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124077) (lf 12885639232) (lf 4094124077) (lf 4094124077)) (node (lf 123160269340830) (lf 8781280757807751200776) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522869) (lf 8560199068592405823526) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 9150503880653881835548) (lf 2214846491) (lf 2214846491)) (node (lf 5973352519) (lf 15435874394) (lf 5973352519) (lf 5973352519)) (node (lf 135805189808295) (lf 8781415865796572561416) (lf 135805189808295) (lf 135805189808295)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 810731505138958360) (lf 155659) (lf 155659)) (node (lf 53330676293657) (lf 131951865233436) (lf 53330676293657) (lf 53330676293657)) (node (lf 50032947060803) (lf 137997837049864) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712081641) (lf 8560199052099731406856) (lf 16712081641) (lf 16712081641))) (node (node (lf 1269899) (lf 102263910252602) (lf 1269899) (lf 1269899)) (node (lf 837764100167843978) (lf 102266661453876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107619411) (lf 1130522263792844822) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 747678904554356756) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 7526974227183351070744) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505322663) (lf 1116992771199811638) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 1130525565012131902) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 8781650062872800903194) (lf 3449251) (lf 3449251))) (node (node (lf 84122707067016) (lf 8855446045267516456984) (lf 84122707067016) (lf 84122707067016)) (node (lf 105565935583414) (lf 123158993305676) (lf 105565935583414) (lf 105565935583414)) (node (lf 1859779) (lf 7969669054559328321544) (lf 1859779) (lf 1859779)) (node (lf 3342667) (lf 7969885260326791331908) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 954848891969896476) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 8855274919476792344620) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1130512367248523272) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498250) (lf 6272559594774731063308) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 6346382602072256233604) (lf 1117004866834595916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 112162266251316) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 1130531060154433562) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 8560262109091584475156) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 9150359763266782461976) (lf 117110136348821) (lf 117110136348821)) (node (lf 991287) (lf 8634031091878768312378) (lf 991287) (lf 991287)) (node (lf 123709622493337) (lf 1130522267282505802) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162391) (lf 7969741127546529169444) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 8634085149367948017748) (lf 13624729795) (lf 13624729795)) (node (lf 129757943185572) (lf 936823494652723208) (lf 129757943185572) (lf 129757943185572)) (node (lf 3359067) (lf 8781587036667273412678) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 11543863340) (lf 11074084997) (lf 11074084997)) (node (lf 6912663591) (lf 8634031084182186917932) (lf 6912663591) (lf 6912663591)) (node (lf 8117504253868195217548) (lf 1130507969470382092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 6272586616372495335436) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 1035945571099918422) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 9150620987438333214772) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1130507971080994852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 8560036930209727168534) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1130534363923857512) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 8560054953404329705510) (lf 3277089) (lf 3277089))) (node (node (lf 10478020867438799962132) (lf 7084387479601361141788) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 7231871349203642138632) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359083) (lf 8560289168072744091736) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 864791193341919286) (lf 1630343) (lf 1630343)) (node (lf 7046733833) (lf 9150666019036560490540) (lf 7046733833) (lf 7046733833)) (node (lf 6510223437) (lf 1130512368053829652) (lf 6510223437) (lf 6510223437)) (node (lf 16040935654) (lf 7674728317161321299980) (lf 16040935654) (lf 16040935654))) (node (node (lf 5570256915) (lf 1053968765970890854) (lf 5570256915) (lf 5570256915)) (node (lf 12148162708) (lf 8855301946572114755638) (lf 12148162708) (lf 12148162708)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 882790193923620890) (lf 2056427) (lf 2056427))) (node (node (lf 48930482233367) (lf 9150503878454858579992) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362575901) (lf 126456722931776) (lf 4362575901) (lf 4362575901)) (node (lf 53332689952801) (lf 6124985639985762959368) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162431) (lf 8560226090190170095654) (lf 3162431) (lf 3162431))) (node (node (lf 2080595991) (lf 8855392004271011168284) (lf 2080595991) (lf 2080595991)) (node (lf 5973270537) (lf 16643981402) (lf 5973270537) (lf 5973270537)) (node (lf 9076843046387410583718) (lf 7969849198544423469064) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 954846692946640920) (lf 548883) (lf 548883)) (node (lf 87046201075363972919787536) (lf 810742496966901804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 138002668888144) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084331) (lf 8781587002582412951560) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 24740152582149) (lf 1053944576446644282) (lf 24740152582149) (lf 24740152582149)) (node (lf 1053944578863022218) (lf 864790090541957172) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134467) (lf 137999044313114) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 972858889278324756) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 8633778871607937433624) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 8634112154473037873206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865689) (lf 1130514570298343492) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 936839987327189024) (lf 3178765) (lf 3178765))) (node (node (lf 118757524684936) (lf 8855491081263790243864) (lf 118757524684936) (lf 118757524684936)) (node (lf 1581121) (lf 9150639015030982262860) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 693629111553441800) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 7969930296323065118788) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 1053928084040663068) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 8633941012189639344172) (lf 3557138469) (lf 3557138469)) (node (lf 12249124497688531386380) (lf 1130525561388253192) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224444022773874507946) (lf 7453151215494289850380) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7527046286980775231620) (lf 963886877550231636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 9150539922645040398388) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217476) (lf 138000118136864) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 855766396733489174) (lf 958549) (lf 958549))) (node (node (lf 7822230220957885309074) (lf 7822230218754297856024) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705077) (lf 117660227125306) (lf 8120705077) (lf 8120705077)) (node (lf 1008925627905638552) (lf 1130522267685158992) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293463) (lf 7969759141945038684196) (lf 3293463) (lf 3293463))) (node (node (lf 711654513434574986) (lf 7527082315773431414812) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 9150621005030519259220) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1071931485487104008) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 8781650087062056714310) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 954862086109429812) (lf 13221601413) (lf 13221601413)) (node (lf 126455045701766) (lf 9150548925446248644652) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 738667307118886924) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 14362001419) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 128654940913716) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1130517866685792292) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 9150422813661565763608) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911211163) (lf 7896161332227578953792) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 630578716770140168) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7453367402570055188518) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230797) (lf 9150422815860589019164) (lf 121506572230797) (lf 121506572230797)) (node (lf 117661100425350) (lf 9150639020528540401750) (lf 117661100425350) (lf 117661100425350)) (node (lf 135805324288167) (lf 7969741112153366380552) (lf 135805324288167) (lf 135805324288167)) (lf 3375473))) (node (node (node (lf 204809) (lf 963870384875814966) (lf 204809) (lf 204809)) (node (lf 32438747504683) (lf 7822239241346715402292) (lf 32438747504683) (lf 32438747504683)) (node (lf 101553901350691461298487312) (lf 1130525562193559572) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792662171728) (lf 8781587004781436207116) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 8265060179407863906358) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 1130512369530224682) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711434936395595836) (lf 1071941381091754010) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 18143619751945) (lf 8634031073187070640152) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 7969660047360073564168) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3350935) (lf 8781623047872106397734) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 117658213859356) (lf 6375596055) (lf 6375596055)) (node (lf 5436383241) (lf 128657893703776) (lf 5436383241) (lf 5436383241)) (node (lf 66528037642343) (lf 7674728314962298044424) (lf 66528037642343) (lf 66528037642343)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 1035911486239457304) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 98967589650476) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1130485978969063432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 8560289124092278980616) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 12483354682) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234469) (lf 9150449850652492824628) (lf 11611234469) (lf 11611234469)) (node (lf 12544308436063486623812) (lf 1130507970409906202) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056439) (lf 7453367392674450538516) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657349) (lf 6641602569237720039448) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 1130534361507938372) (lf 8120901657) (lf 8120901657)) (node (lf 3162383) (lf 936856480001851424) (lf 3162383) (lf 3162383))) (node (node (lf 32437539397651) (lf 131951596797976) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 136353133035596) (lf 1597507) (lf 1597507)) (node (lf 15638225061) (lf 7969687068957837836296) (lf 15638225061) (lf 15638225061)) (node (lf 3424597) (lf 8560289157077627813956) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 10470121500) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 918828888023990316) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793849541) (lf 1130485979237498892) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 8559955859918876213260) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723245044590002182) (lf 1080980467862077524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174653585) (lf 9150548929844295155764) (lf 16174653585) (lf 16174653585)) (node (lf 990910679573102740) (lf 138002265882656) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147479) (lf 999881586956828694) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 8633886957998994522136) (lf 1237015) (lf 1237015)) (node (lf 532505) (lf 12482986042) (lf 532505) (lf 532505)) (node (lf 52232909905947) (lf 1130531063778312272) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 8781541981979301953572) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 9150395794262824747036) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 128657088397396) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 7305649318299359805448) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375457) (lf 8560226109981379395658) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7231862348606289805445) (lf 1053941278180196404) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 319525) (lf 11543461932) (lf 319525) (lf 319525)) (node (lf 7449747535) (lf 1130485979774369812) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 972854491231813644) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14026940557) (lf 136348502523994) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 7084387493895012302902) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1130496976098770982) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712122600) (lf 7969885235038023893014) (lf 16712122600) (lf 16712122600))) (node (node (lf 7896026205551489900678) (lf 8486367048604578218008) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126002723126591642) (lf 963875879414054976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913148743045081579550) (lf 7305541231908302716936) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 7674737338654227218470) (lf 3244331) (lf 3244331))) (node (node (lf 120956816408716) (lf 8265060165114212745244) (lf 120956816408716) (lf 120956816408716)) (node (lf 5436399685) (lf 1053965465221333082) (lf 5436399685) (lf 5436399685)) (node (lf 127008828350631) (lf 7305676339897124077576) (lf 127008828350631) (lf 127008828350631)) (lf 3482023))) (node (node (node (lf 83572078723204) (lf 1035927979182309430) (lf 83572078723204) (lf 83572078723204)) (node (lf 58827831894059) (lf 8486322028001467220020) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353681) (lf 1130493676490096662) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194345) (lf 7305586274501646270484) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 15704580202) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680279) (lf 7896161326730020814902) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882133) (lf 1130525563669954602) (lf 66526426882133) (lf 66526426882133)) (node (lf 16779149532) (lf 7453232287984164061210) (lf 16779149532) (lf 16779149532))) (node (node (lf 2214797321) (lf 8265105198911463276568) (lf 2214797321) (lf 2214797321)) (node (lf 96111964126363120197550110) (lf 116561923440716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890961617) (lf 675614713043927048) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227975) (lf 7674728333653995716650) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 10469720092) (lf 14966579355) (lf 14966579355)) (node (lf 7047159889) (lf 9150639029324633423974) (lf 7047159889) (lf 7047159889)) (node (lf 860263) (lf 7453376393276635529224) (lf 860263) (lf 860263)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 702645113813434392) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 8855491083462813499420) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101532535098593280008) (lf 131957099724906) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175145191) (lf 8781541966586139164680) (lf 16175145191) (lf 16175145191))) (node (node (lf 352267) (lf 12214919222) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 837768492777685044) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 1130512368188047382) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 7305604288900155785236) (lf 16175145169) (lf 16175145169))) (node (node (lf 46731190542357) (lf 6346382606463792283672) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 1008906378532306998) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 1130514569895690302) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 7453367395972985421850) (lf 3252619) (lf 3252619))) (node (node (lf 119307280507029) (lf 1116976278525394968) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691405471) (lf 13690945612) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 8560181067388035842110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 128656485138570) (lf 1130496974085505032) (lf 128656485138570) (lf 128656485138570)) (node (lf 131407411962027) (lf 666609712812425228) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 1008918476045942860) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218149) (lf 8633995059783214399540) (lf 15906218149) (lf 15906218149)) (node (lf 119311307530389) (lf 1130522264061280282) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056403) (lf 7674755343157132083220) (lf 2056403) (lf 2056403))) (node (node (lf 117110136316053) (lf 774702704831594520) (lf 117110136316053) (lf 117110136316053)) (node (lf 532535) (lf 8633995063081749282874) (lf 532535) (lf 532535)) (node (lf 123709622509721) (lf 1130531063107223622) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326223) (lf 7305658340891777351716) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 8633850931400998748188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 117661971955796) (lf 13624713411) (lf 13624713411)) (node (lf 15637979301) (lf 855758700152094728) (lf 15637979301) (lf 15637979301)) (node (lf 3408215) (lf 7969930297422576746566) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 1116987274648551468) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1130493675819008012) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 693631310576697356) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302663) (lf 1008923973335646294) (lf 1302663) (lf 1302663)) (node (lf 16107700368) (lf 12080332852) (lf 16107700368) (lf 16107700368)) (node (lf 65427317907527) (lf 138004682096672) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130791) (lf 7453232285785140805654) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 7527091320773662916632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 9150639005135377612858) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1130534362850115672) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 8560262117887677497380) (lf 3178785) (lf 3178785))) (node (node (lf 33537051025429) (lf 8486322014807327686684) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758931077) (lf 1117010363385856086) (lf 13758931077) (lf 13758931077)) (node (lf 131407277777123) (lf 8560027915313891016712) (lf 131407277777123) (lf 131407277777123)) (node (lf 3514795) (lf 8560289163674697580624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 12080734260) (lf 1122439) (lf 1122439)) (node (lf 7046750217) (lf 8855491092258906521644) (lf 7046750217) (lf 7046750217)) (node (lf 7449731143) (lf 1130496974890811412) (lf 7449731143) (lf 7449731143)) (node (lf 131957436268774) (lf 7969741114352389636108) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1543675923) (lf 1117015862219309152) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 102266795671606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 1130517866820010022) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007723) (lf 8560262110191096102934) (lf 1007723) (lf 1007723))) (node (node (lf 1677910037) (lf 8265060162915189489688) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 9150593972437638709312) (lf 4094124061) (lf 4094124061)) (node (lf 14967029918) (lf 5534689829625983565832) (lf 14967029918) (lf 14967029918)) (node (lf 3178809) (lf 8781559997477323096102) (lf 3178809) (lf 3178809))) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 7047094343) (lf 1117021358502264922) (lf 7047094343) (lf 7047094343)) (node (lf 9076870068535266394310) (lf 7305766411889671651336) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 819738704125280280) (lf 286731) (lf 286731)) (node (lf 87045020344130017658339344) (lf 136349911810076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829040083011) (lf 137999850315814) (lf 58829040083011) (lf 58829040083011)) (node (lf 136355549880550) (lf 7969930263337716285448) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1400971) (lf 1008908577555300359) (lf 1400971) (lf 1400971)) (node (lf 1053936882281627786) (lf 7527136372163099492404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430150867) (lf 1130525562327777302) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 882786895388737556) (lf 958547) (lf 958547))) (node (node (lf 83418980840614172431630340) (lf 7895909108658213191704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322647) (lf 12214550582) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 1130531062570352702) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 747687700647411744) (lf 3482023) (lf 3482023))) (node (node (lf 972861642219094152) (lf 9150593950447406153752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935583390) (lf 8634112166567665778764) (lf 105565935583390) (lf 105565935583390)) (node (lf 1859747) (lf 8191029983444245594120) (lf 1859747) (lf 1859747)) (node (lf 3440973) (lf 8191246189211708604484) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335435) (lf 85771235835932) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1130514566271811592) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498218) (lf 7010429357724455305228) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7526974222789667537028) (lf 1117004867103031372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 7896161325630509187124) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 1130534358689366042) (lf 121510599237781) (lf 121510599237781)) (node (lf 1728691) (lf 6125012669280108625942) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283269) (lf 94568200896536) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120623129) (lf 9150539925943575281722) (lf 8120623129) (lf 8120623129)) (node (lf 136903762026649) (lf 1130525565817438282) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211543) (lf 8191102056431446442020) (lf 3211543) (lf 3211543))) (node (node (lf 102815008792731) (lf 6715425576528734748700) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161600707) (lf 8855446078252865290324) (lf 14161600707) (lf 14161600707)) (node (lf 127558517031076) (lf 972852292208558088) (lf 127558517031076) (lf 127558517031076)) (node (lf 3391835) (lf 8191327255104513048646) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 819754097288069172) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 9150539918246993887276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 1130511268005314572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 7231817308207136849932) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 1080981567373705302) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (node (lf 122610110882003) (lf 1130511269615927332) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 8781397859094644441110) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171548823) (lf 7822257240352062128152) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550665770) (lf 8633995066380284166208) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832803997) (lf 5460866824533992112136) (lf 14832803997) (lf 14832803997)) (node (lf 3326241) (lf 7969849215037097885734) (lf 3326241) (lf 3326241))) (node (node (lf 10478020867438799912972) (lf 7527109337371195686940) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 6912925767) (lf 9150593984532266614870) (lf 6912925767) (lf 6912925767)) (node (lf 131407277777095) (lf 7305658325498614562824) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457387) (lf 8781695132953935151192) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 918834388602028086) (lf 1122313) (lf 1122313)) (node (lf 860169) (lf 131952938975276) (lf 860169) (lf 860169)) (node (lf 7583965261) (lf 1130514567077117972) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 7969876222341210996748) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1080990363466727526) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 9150449851752004452406) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571222) (lf 1130534359494672422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056379) (lf 891797393312579610) (lf 2056379) (lf 2056379))) (node (node (lf 1677910025) (lf 112160387203096) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 128655746220096) (lf 4094074925) (lf 4094074925)) (node (lf 53332287299617) (lf 7231790284410349322248) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 8781587019075087368230) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 7047012361) (lf 9150621011627589025888) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266164902) (lf 8560145008904202862600) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 963853892201398296) (lf 548899) (lf 548899)) (node (lf 87046201075363972785569808) (lf 8633886968994110799916) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99739700883462732043010058) (lf 138004682154094) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564976683) (lf 8191327221019652587528) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 42334217707533) (lf 1053944576715079738) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 8265006135112823734324) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1130493676758532122) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 8560027921910960783380) (lf 1007699) (lf 1007699))) (node (node (lf 99516339626131) (lf 8855139800492854706200) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 126456051843126) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 1130517868833275972) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 972868784883023904) (lf 3195149) (lf 3195149))) (node (node (lf 118757524668552) (lf 9150638986443679940632) (lf 118757524668552) (lf 118757524668552)) (node (lf 35738356260897) (lf 128656551526476) (lf 35738356260897) (lf 35738356260897)) (node (lf 15772442819) (lf 6051225685288554807304) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 8191291225207982391364) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 9150449846254446313516) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531337228) (lf 1130531058946473992) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194667) (lf 7674512144379207122956) (lf 7584194667) (lf 7584194667))) (node (node (lf 385041) (lf 963886877818667092) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 116560312827956) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573217428) (lf 138001460477984) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958517) (lf 882787994900365334) (lf 958517) (lf 958517))) (node (node (lf 7822230218758660702340) (lf 7896017195049270280216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434201) (lf 1008908577555562554) (lf 434201) (lf 434201)) (node (lf 1117012018962530456) (lf 1130525566220091472) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3326231) (lf 8560145024297365651492) (lf 3326231) (lf 3326231))) (node (node (lf 837756402579759242) (lf 7896017197248293535772) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8338874188302428700867) (lf 126458065109076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 6125057697579801018376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 8781695123058330501190) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074183301) (lf 98965375369268) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 117659287601196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 1130525561656688652) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 747674506507845644) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 123154631229530) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 9150666023434607001652) (lf 12550856883) (lf 12550856883)) (node (lf 135804653084887) (lf 1130525563267301412) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121032793) (lf 7453367393773962166294) (lf 8121032793) (lf 8121032793))) (node (node (lf 6715326495144419672198) (lf 102264782405656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004372998078634) (lf 8265096213702441074752) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034775) (lf 6051162634893771505672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 7674728331454972461094) (lf 3408169) (lf 3408169))) (node (node (lf 121506572181645) (lf 102265050841116) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457193447558) (lf 128657222615126) (lf 126457193447558) (lf 126457193447558)) (node (lf 128108608413863) (lf 8191102041038283653128) (lf 128108608413863) (lf 128108608413863)) (lf 3408241))) (node (node (node (lf 684626317392527492) (lf 100064886997046) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827026571307) (lf 7896026217641687826484) (lf 58827026571307) (lf 58827026571307)) (node (lf 132506252353741) (lf 1130534358286712852) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792527921232) (lf 8560262104693537964044) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 8633995060882726027318) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 1130514568553513002) (lf 1777753) (lf 1777753)) (node (lf 2056429) (lf 8191093043734633545754) (lf 2056429) (lf 2056429))) (node (node (lf 2214797333) (lf 8855392002071987912728) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244535) (lf 8634031101774372962380) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401054597152) (lf 8191020976244990836744) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 8560289140584953397286) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1035913683048022044) (lf 6375858207) (lf 6375858207)) (node (lf 7047159877) (lf 9150666047623862812768) (lf 7047159877) (lf 7047159877)) (node (lf 7584161895) (lf 7969876220142187741192) (lf 7584161895) (lf 7584161895)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 1053925885017407512) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 7527091331768779194412) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 1130488177992351752) (lf 129206375243971) (lf 129206375243971)) (node (lf 58830516477995) (lf 8781650052977196253192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017446539126980612) (lf 12483387450) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234445) (lf 105565196386356) (lf 11611234445) (lf 11611234445)) (node (lf 12544308436063486623764) (lf 1130511268944838682) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 99516339658901) (lf 6715389545532692463640) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362526773) (lf 136351656640566) (lf 4362526773) (lf 4362526773)) (node (lf 123709622509781) (lf 1130514570432561222) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 972891874627551264) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 136349643374616) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 8265105231896812109908) (lf 4765294659) (lf 4765294659)) (node (lf 15906660549) (lf 8559982879317617229832) (lf 15906660549) (lf 15906660549)) (node (lf 3473749) (lf 7674755370644922777670) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 837764098019508268) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 8265060173910305767468) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 1130488178260787212) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 8781316788803793485836) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187979) (lf 1117009264881107028) (lf 1187979) (lf 1187979)) (node (lf 16174817425) (lf 117659824472116) (lf 16174817425) (lf 16174817425)) (node (lf 1761367) (lf 138002668584992) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1071939182068498454) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 8855247886883911794712) (lf 47832447000599) (lf 47832447000599)) (node (lf 991297) (lf 9150593969139103825978) (lf 991297) (lf 991297)) (node (lf 52232909840411) (lf 1130534362313244752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7969930278730879074340) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 98966515908636) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931139) (lf 9150666041026793046100) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 7453223270889304653832) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 8781587038866296668234) (lf 3408225) (lf 3408225)))) (node (node (node (lf 73735) (lf 1080962875944468532) (lf 73735) (lf 73735)) (node (lf 2617548809) (lf 8634085127377715462188) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 1130488178797658132) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833839) (lf 6272631652368769122316) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187977) (lf 1106010) (lf 1187977) (lf 1187977)) (node (lf 12550824083) (lf 7527109351664846848054) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1130507971215212582) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712122584) (lf 8191246163922941165590) (lf 16712122584) (lf 16712122584))) (node (node (lf 7896026205551422750854) (lf 8855301930079440338968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227823600260169882) (lf 9150548936441364922432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025162911) (lf 7453115184498247565320) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260715) (lf 7969885243834116915238) (lf 3260715) (lf 3260715))) (node (node (lf 990878240020267148) (lf 8486421093999130017820) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973270597) (lf 1117015860944044122) (lf 5973270597) (lf 5973270597)) (node (lf 135805726941383) (lf 7674611221371986198536) (lf 135805726941383) (lf 135805726941383)) (lf 3506545))) (node (node (node (lf 83572548509830) (lf 1053942377691824182) (lf 83572548509830) (lf 83572548509830)) (node (lf 90067113590792198824411146) (lf 8633895980591412068404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429430988) (lf 1130494776001740822) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175194321) (lf 7674521155976508391444) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 15704612970) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 8265096208204882935862) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 1130531061228175402) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 7674593216869081333786) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233353) (lf 8634040080386325397528) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732417495893935505438) (lf 9150548943038434689100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709958095064) (lf 6051207670890045292552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260743) (lf 7674737340853250474026) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 9150593952646429409308) (lf 12819095703) (lf 12819095703)) (node (lf 5973352457) (lf 128658296356966) (lf 5973352457) (lf 5973352457)) (node (lf 8121098345) (lf 7674737322161552801800) (lf 8121098345) (lf 8121098345)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 702645114081869848) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 9150638988642703196188) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 136355146301546) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 7674755336560062316552) (lf 16712016103) (lf 16712016103))) (node (node (lf 614411) (lf 918836587893719098) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 8855274923874838855732) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 1130514567211335702) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 7969687075554907602964) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46732801155093) (lf 6715317487938654404632) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 1053942375477100598) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401625) (lf 1130517868430622782) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 7674728324857902694426) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507017) (lf 10201284632) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115691372703) (lf 8634085144969901506636) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892579) (lf 7453160220494521352200) (lf 1892579) (lf 1892579)) (node (lf 3195211) (lf 8560226103384309628990) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 810733703893778460) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 7896044227642150830124) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 1130507969201946632) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 6051198665889813790732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 1035940073810214988) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906218125) (lf 8855355988668131672116) (lf 15906218125) (lf 15906218125)) (node (lf 121510330785989) (lf 999883787524096026) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 8191291198819703324692) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626117) (lf 8633850929201975492632) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705079) (lf 9150503897146556252218) (lf 8120705079) (lf 8120705079)) (node (lf 136903762043033) (lf 1130534361642156102) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195157) (lf 7453232293481722200100) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 8855211860285916020764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 1117009263874228308) (lf 14161584323) (lf 14161584323)) (node (lf 15906414757) (lf 882780298318970888) (lf 15906414757) (lf 15906414757)) (node (lf 3424599) (lf 8191291226307494019142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 3691307043) (lf 112161729380396) (lf 3691307043) (lf 3691307043)) (node (lf 121509793800333) (lf 1130494775330652172) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 6051225687487578062860) (lf 15906726061) (lf 15906726061))) (node (node (lf 86871083401350) (lf 1008923970718318603) (lf 86871083401350) (lf 86871083401350)) (node (lf 1466419) (lf 9150593965840568942644) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130494776941264932) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 7674593214670058078230) (lf 16712130775) (lf 16712130775))) (node (node (lf 100615582834835) (lf 8633895965198249279512) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638710399003) (lf 128655343566906) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305037) (lf 1130531064717836382) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 8560289139485441769508) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 8633895967397272535068) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295801989) (lf 14362034262) (lf 14295801989) (lf 14295801989)) (node (lf 128108608643271) (lf 6272640657369000624136) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359079) (lf 8781650092559614853200) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 837769590141796359) (lf 1237127) (lf 1237127)) (node (lf 303113) (lf 9150638997438796218412) (lf 303113) (lf 303113)) (node (lf 7449862223) (lf 1130507970007253012) (lf 7449862223) (lf 7449862223)) (node (lf 16108085482) (lf 8560036924712169029644) (lf 16108085482) (lf 16108085482))) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 7896071254737473241142) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1130522264866586662) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007707) (lf 738675003700281370) (lf 1007707) (lf 1007707))) (node (node (lf 18143619768329) (lf 8486421091800106762264) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575925) (lf 123158187999296) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 5682263782215928414216) (lf 1843297) (lf 1843297)) (node (lf 3227961) (lf 7969930279830390702118) (lf 3227961) (lf 3227961))) (node (node (lf 4228128799) (lf 7896161312436369653788) (lf 4228128799) (lf 4228128799)) (node (lf 5436399625) (lf 15704342618) (lf 5436399625) (lf 5436399625)) (node (lf 9076870068535266394278) (lf 7453340364479616499720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 837753102903230488) (lf 548875) (lf 548875)) (node (lf 87046200935750735069642768) (lf 6862999537914772619308) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 138000118751274) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 8191291192222633558024) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 1008908580441292858) (lf 1663115) (lf 1663115)) (node (lf 1053944578930204810) (lf 7822284277342989189172) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14295916739) (lf 1130531059885998102) (lf 14295916739) (lf 14295916739)) (node (lf 1007735) (lf 891794094777696276) (lf 1007735) (lf 1007735))) (node (node (lf 86321931657363) (lf 8264843990133075312664) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 9150593966940080570422) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 1130534361105285182) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 1044925280483049504) (lf 3514795) (lf 3514795))) (node (node (lf 118757524684948) (lf 123155503644696) (lf 118757524684948) (lf 118757524684948)) (node (lf 105565935550622) (lf 126457528238156) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772475619) (lf 8559964864919107715080) (lf 15772475619) (lf 15772475619)) (node (lf 3457357) (lf 8560181070686570725444) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 1008892084880637959) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 7231790286609372577804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 13691314252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 137999715434528) (lf 119311307415701) (lf 119311307415701)) (node (lf 1126035161941164210) (lf 8781343815899115896854) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 6641530511650192507012) (lf 6715425574329711493144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532533) (lf 116560715481146) (lf 532533) (lf 532533)) (node (lf 136904298930329) (lf 1130531063375659082) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227927) (lf 8560036937906308562980) (lf 3227927) (lf 3227927))) (node (node (lf 102814874558611) (lf 6862999529118679597084) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 129757540286628) (lf 999873890375434248) (lf 129757540286628) (lf 129757540286628)) (node (lf 3440987) (lf 8560262136579375169606) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 864790093830291508) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 116559775957036) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132620) (lf 1130512367516958732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 7305604284502109274124) (lf 1941709) (lf 1941709))) (node (node (lf 5435957261) (lf 1117010364661170262) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8855491096656953032756) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 1130512369127571492) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7969849206241004863510) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782161559) (lf 8264979098121896673304) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276715) (lf 9150503900445091135552) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 5534653800828964536328) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 8560145025396877279270) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 8633913981795782049820) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 123159664394326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 7453232278088559411208) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 8781695136252470034526) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73733) (lf 918834388870463542) (lf 73733) (lf 73733)) (node (lf 1333122666856742920) (lf 136350985551916) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 62128917192781) (lf 936830094608564244) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 7674755338759085572108) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 105565330604086) (lf 12148048020) (lf 12148048020)) (node (lf 9076770979996205891734) (lf 1130507971483648042) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007677) (lf 936833390257373210) (lf 1007677) (lf 1007677))) (node (node (lf 48929945346057) (lf 7896161310237346398232) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074909) (lf 9150666030031676768320) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 7305577260705321746440) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277119) (lf 8191327237512327004198) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 5973352517) (lf 126458870415456) (lf 5973352517) (lf 5973352517)) (node (lf 9076870067985174806694) (lf 7305793433487435923464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889888475185176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8855247897879028072492) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1130480481410842632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 8560262102494514708488) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 1116994971229945914) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 8486367063997741006900) (lf 24741897609229) (lf 24741897609229)) (node (lf 963886882651390098) (lf 1130494776270176282) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 811091) (lf 8560036929110215540756) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 9150287705672744402968) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 9150639002936354357302) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288921) (lf 1130522266879852612) (lf 6510288921) (lf 6510288921)) (node (lf 3244301) (lf 1044926379994693664) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 128653061865496) (lf 1269787) (lf 1269787)) (node (lf 4362592289) (lf 9150666036628746534988) (lf 4362592289) (lf 4362592289)) (node (lf 15772442787) (lf 6125012661583527231496) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 8560226106682844512324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 1116978478823964700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 105564659515436) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 1130534357481406472) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 7969660049559096819724) (lf 7315742797) (lf 7315742797))) (node (node (lf 385055) (lf 1008922873824018516) (lf 385055) (lf 385055)) (node (lf 12953428113) (lf 963869282344288308) (lf 12953428113) (lf 12953428113)) (node (lf 972894631594852500) (lf 138001863180320) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 936831191234117654) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 8264952076524132401176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 991285) (lf 1053944574500356154) (lf 991285) (lf 991285)) (node (lf 1117015867454570648) (lf 1044949470611832912) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3162395) (lf 7674737337554715590692) (lf 3162395) (lf 3162395))) (node (node (lf 837755303000948874) (lf 810733700873879580) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1613893) (lf 8855491114249139077204) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 6272631650169745866760) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 7969930299621600002122) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 1008905281637974068) (lf 13221666949) (lf 13221666949)) (node (lf 126456052375686) (lf 1053936877918961708) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465223) (lf 1044912087619141644) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 882782497342226444) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 128649974726663) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 131953475846196) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1130531060825522212) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 7674728322658879438870) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7895918115861830975622) (lf 7896071238244798824472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078618) (lf 9150539929242110165056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105784551419033653416149022) (lf 6124949611188743929864) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 7969876236634862157862) (lf 3162411) (lf 3162411))) (node (node (lf 86321998758028) (lf 9150449837458353291292) (lf 86321998758028) (lf 86321998758028)) (node (lf 126458200121478) (lf 131955757547606) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407143526599) (lf 8560036922513145774088) (lf 131407143526599) (lf 131407143526599)) (lf 3441009))) (node (node (node (lf 684626317392527492) (lf 1008906381149601846) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831877675) (lf 819754094268170292) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556881) (lf 1130488178931875862) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194349) (lf 675621310113693716) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 1117021359509012586) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 8855355989767643299894) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 1130517867088445482) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056413) (lf 8560027925209495666714) (lf 2056413) (lf 2056413))) (node (node (lf 1677893641) (lf 9150539907251877609496) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244527) (lf 8855392030659290234956) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025212121) (lf 8559955857719852957704) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162439) (lf 8781695105466144456742) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 1053928081825939484) (lf 10671579287) (lf 10671579287)) (node (lf 5973254153) (lf 131956428636256) (lf 5973254153) (lf 5973254153)) (node (lf 7584161895) (lf 8191237149027105013768) (lf 7584161895) (lf 7584161895)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 1080947482513244184) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 819749696221659180) (lf 11476967587) (lf 11476967587)) (node (lf 112163810721930) (lf 137997836353544) (lf 112163810721930) (lf 112163810721930)) (node (lf 109412288176133265261609034) (lf 8781695088973470040072) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 95118293082253) (lf 1116998270033264704) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218155) (lf 7896125296833490157620) (lf 15906218155) (lf 15906218155)) (node (lf 102762974708232082422267924) (lf 1130512368456482842) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023635) (lf 7674737328758622568468) (lf 2023635) (lf 2023635))) (node (node (lf 117108525703317) (lf 7527046284777389129752) (lf 117108525703317) (lf 117108525703317)) (node (lf 450613) (lf 864793389076840506) (lf 450613) (lf 450613)) (node (lf 136903762043093) (lf 1130517868967493702) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244303) (lf 1044953867785797664) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 8634040113371674230868) (lf 5033730115) (lf 5033730115)) (node (lf 15235326117) (lf 8781343808202534502408) (lf 15235326117) (lf 15235326117)) (node (lf 3490133) (lf 8191264204709729747014) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 918828891312324652) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 8486421102795223040044) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301381) (lf 76973665943564) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 7231799293808627335180) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 1117009265149542484) (lf 1187975) (lf 1187975)) (node (lf 12886311056) (lf 1035926877187555380) (lf 12886311056) (lf 12886311056)) (node (lf 48934106488855) (lf 138003205521440) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 8560027923010472411158) (lf 7986798679) (lf 7986798679))) (node (node (lf 84022336846697872777953286) (lf 9150395792063801491480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120705049) (lf 123157785346106) (lf 8120705049) (lf 8120705049)) (node (lf 12765696389844703002698) (lf 999917872787210328) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293467) (lf 8191291207615796346916) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 6863008536317934354460) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 131955623329876) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 7674584199774221926408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 8560262138778398425162) (lf 3440993) (lf 3440993)))) (node (node (node (lf 188423) (lf 1116991672695062580) (lf 188423) (lf 188423)) (node (lf 7046750245) (lf 9150593961442522431532) (lf 7046750245) (lf 7046750245)) (node (lf 6375989323) (lf 137998641659924) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143398363182) (lf 8560027917512914272268) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14026940553) (lf 1138778) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 837769592289312822) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1130511269750145062) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708339416) (lf 7674755344256643710998) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1253401) (lf 9150449835259330035736) (lf 1253401) (lf 1253401)) (node (lf 4362575931) (lf 117660629778496) (lf 4362575931) (lf 4362575931)) (node (lf 15034212566) (lf 7674476113383164837896) (lf 15034212566) (lf 15034212566)) (node (lf 3457325) (lf 8191246172719034187814) (lf 3457325) (lf 3457325))) (node (node (lf 120956816359564) (lf 8633995046589074866204) (lf 120956816359564) (lf 120956816359564)) (node (lf 7047012421) (lf 15033172058) (lf 7047012421) (lf 7047012421)) (node (lf 135805726941351) (lf 7969759126551875895304) (lf 135805726941351) (lf 135805726941351)) (lf 3359091))) (node (node (node (lf 1138699) (lf 1080963975187660854) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 9150404814656219037748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329734800) (lf 1130496975025029142) (lf 123159329734800) (lf 123159329734800)) (node (lf 132507057856721) (lf 6051225691885624573972) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7748434236364146507923) (lf 1117024658043895920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 116560447045686) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288983) (lf 1130534359763107882) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 7969741122048971030554) (lf 3195139) (lf 3195139))) (node (node (lf 5972959257) (lf 9150548914451132366872) (lf 5972959257) (lf 5972959257)) (node (lf 11732417495893667069982) (lf 117661435084876) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709958095056) (lf 6124994647185017716744) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342663) (lf 8191327239711350259754) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (node (lf 7047094281) (lf 131956831289446) (lf 7047094281) (lf 7047094281)) (node (lf 8121098345) (lf 7969885227341442498568) (lf 8121098345) (lf 8121098345)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p35323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc409f872d0e021ce40d2827b141100061398cc518b20a543768391071a0bc41c990b3000206ec0df909719590006066907b010208343a287470dfa1c043958715013200040018039008200ec09f8c75186e421c64850b382be05d40bd90b198ea30dc02a807a8f1342a401380c718b209cc6628031211a32b40df90ad19fe1bd4154821d19da0aac0308035019a41ec04086eb040207f42128d49192234c483880e90a7a1e22857c7f30e7142b613986ed0dd60a6c1498225215733b412d8cd8a15309cc37680c1214f0adc1c6491f8dd6409421e84391a4e346c1ed8d3c8f13069c05d84058e721fcc38e4273880a421467f8085198a41ec48f80c1018608040fe81f91a923244656907102d241d40748273019a034406a8c59186e34f402380af084e10e42218d311a3614f41cf81a7082a1cf43e7878884e7017c04286ed0dd61c1405d827304ea2d1a84cc745041d1c16074805f0e09247e66290992126247c1848ced214e03741308c36a14f421467f84051052429684880c690531bdc37686eb0112022c0ed883304ee20a2851c20d017641de83b8744a143076484fc18300ed247e84982f1198a41ec84886ed1922017c0b4838d0726247c09f872b0dfa1d1484c820d019203340688c59213b30dc84dc04700f142660dd9097195a41d40df80d918b1425e3769095811606d283ad075037e022462c50938dda0e42848c6a70d36019c034831720d9423e07480bb0e0b1c6c38e871f0dfa1c0438287450e721cbc10781a70aaa0502846c1f920d5422e39887cf0ea14226106810b0e8e1c9e3f98726a10f060c03d50858dda1bac841c08d051d420606a8d3ca0ff10e4210491f81c603a448f507d811e109283cc6ed20f141ee0f086ed03c607946568c91144f022c83c4405880a41b4513507981ea06e283bc7f10e3541d60dd81bd037e31d462c9073809e02aa838c6eb08c6117c837cd27204a34c2836c6ed018a0e42513c40520ce1c2c5138c368e171c2c03c50678dda03041c84a2784ce098466c8ced0fcb01a43ecc21d04a110162028c370e2301943eb4405880a1a6c36d84050c0e09841338ced19b21c36034821d04a51b5638687d8880b289c53786d51092101435c86bb14c629543028711186e1f5e3858ffe8e2329b4352869b00e624b4292814f14c211c469e8ffb09e617541308cec8e171bd4351804b009a16ba202c6d509ea17c43758a6910921b5c3f287ed0e221c343e387830e1629b43028a630b0a16f43eb8c37080a0f6c68d80dd14a3013403c4405986e1bd43518d3d080a037c1db8079009616ba3ebc3e70d0a34f2385c5f10daa13d436b87e90e161f5c3758a690c6a19c2524c0d700ed289e35186f50b5616a402c8d4b144e3fcc1368c36944f352c69e83ff200230da36ad0670da9268e010803504851b5636a8a6e924b01347f9491fa0d632b236ac6d503fa247c6a28341124a051c8358cad0dee1bb435285050a1e29445138a49033e12d408f89a2924b1414491491f9a8a1bac0a7815120da349c48f8d31011e10941d283dd1a35247e6a289250dd60d04493840f0a1e0f7448f89210782346a836d06b195a3514375902509c634c46a4853d124b146c492506b8dda41a604581b88dab41a46a286a50d360c2464886d51a9641ac2778d27097e2952835c0690baa0f5401a8252a0d31a9c34d8316a0cf1a6c36e50358a2a11c42fe9034a0cb152c25950638a3e1b72830c22704521aba387c70f0fdd417e0a783168143028422945f98d7217e436b41cb833e072a3b0c7f90ec1417608e904ca0b71afc1e684c8a09b0b3417545738de615cc82687f6a0b31b2436e5017a02e00da82bc5710d66121c3df879b0939415636385270db9414e08e9051859e0baa827c56f0f3241363fc87bca097047c0ec5049891a14842a6811f0969411e1679045824a0baa3cdc7eb0f35410e30490418d8a1b6a81fc7970f5720043d5503d8f2e1e8e40087a2a0770af406350398a9e02840ed44cb8d86140c09e84caa06f152c32783c1089140d636b856f0fd21fac3df50338b521be425950318d6613e4243849aa05f007401983c8a05b088410f835aa0570d6c814c08d043e0a3203dc06500f5409e1d5841ea04b023c1d5842487d30fa470683e51bfd0fa68118e1107d237f21adc6ed06b51dae3f8876aa0470fec1f18e02a04301ac1ea86cb07a5407e3be901d8f9e1cc280dc3d50b8e17443575019859e0ba280bc22104461aba80ac06b07a5404e363855ea02303cc24b500f8a8e113a806c6c50dbd402e22a8472a01303b409850078a8e114a802c6530df5400e37586ed168d40060328fff81ba01e2278c06500f1107e047841e89d713c434f84ea9ffb1bdc2c14ffb89063fe606085609fef30b429e8c329fdf023c1d28fee9feb01ac1d183d49fe7019406f80789fe3019406f80769fdf10dc20f4fed8926125435682e91fd7090411c80369fd3153c37d4fe78dce103c31b853f1fcb1bcc3d58fe390021fd27f0c22505151d7e379875f0fb61ff27efc6531fbb151c37d4fdb8d5a1a7c0fb81f906292f2e373840f0a852eb607e81b297432e845d684fb17952e86280850d17413f662478491006d3f5e31e86749fab1b9c2aa848b0a7d3f4627f846b1fa12b9e19e832b15ce140457446d78d621b5a7e9c46d08e22e227e8c3cd0805) (ReplayFast.packedGroup 6 0x1c4c0cb893b0182030c376824704e606dc0dd820d01320e4c206c295057d09ce83c8c7901861bac01980e301de109400b8c5b190e10340e3809a82e741e40fd8c8d22ce07e464082b118f203440f0805d22d202ec38d87f10e8a441c62d817304ba31ec13990d8a2d302140408c7f22b630ea8b3c6eb08be118c6439025190945960dd81b6a23f07e465a816701a207ec68581e100ba1bac88f8c6701ca05042638d03204a3414043845f0175447e0fc8cb501a207ec68581e101860174376910701de312c0db8081037602ec22f845908c643c46824273837641e40f08c7b18f209cc88f51638556086c04286eb0e421d4405d824d0b66196c33590711a914586376910aa2bf03a40f5808506960bf40d2914521521cea8aec6eb0eda1dc43f187b70e9e1c8c12680bb0b66119c3359070a29b087c8a6477f8ee61dfa8adc0890dd61bb414e828ea2b319ec33350d5a1aa02ea8abc0510542455610f8242880b0d2c05d84050349454e0688cb0a2a30234893514f81b20afa8a6c6eb0dda023414d8290a253058c8944c8b997e322a8a5c055043a090a8a4c34b0349318601d803d18c2436461c514781820afa8a2c0e9027d450e1a5827ca283122c2aa8540a27f1bb40fc838c836b022c37b86ed057e030406c81b5227b41ac07781dea24f1bac37691269277444449d8c5d00da44ee83c86a70d36062c87c8314a26f017406881e5041a04fc882d0a90e9124ee62e907922221a9c34d831521f224ec8828c5b225305cc63c493b8d4e1a6c62e907922220c548488317211a00c412990f905d61bac49d8337132a329630386da98bb44a462e8ca5225b01940248ffe994b444434d86eb0d4a30746529137070e4244649826704c209b40bd8c95192e32ac10e830904a631dc2ea8c9f225a064c89d8ca909e6131c5ea513ba27614942b0513b8abe15e41f38ca2a27312f42af8ca8a26f0e6465251338d4e1a6c1894ca5994a4444376807322660e3406280c103fa0b14353869b062e099c1368c951956087434282531946175489ac3e7193d44ce8948c5d22221a9c34d912d030a0c52896c6eb132d32966529133225a0b12899cca50dee1bac0708ca31926160c2b68bf2a2633254897c0d905460afa896c40107fa32ac3428ca2a2531bdc080912903b20b8c64a86eb21b244ae87b8a08a1b3022406c82a321b144a608086a705d61bac56947098e121e52893c2250525449637987e70ff21fda891c01d008e077c0db4cbf997e31e40be8c1a997f05bc0b58c1e9917322c65f8167186142c606080c52161448633e86668e1f1c3c3cf511f8dee030489082bea223447c88851218546077a3d6c7f90f59447e375911f0656301a88fc6eb11fa2f9c353869b0dda0ca418f86dd132e2b4c293852f05d62f542af8bf3022204742aa81b719514476854875a8fd31fac3f4511b8e4602ea88ccc9b20f232023ccc7f90f31445e08e82eaa22b10946825113852633ba801c39320061bac888837516d944463758b18a21f34142308d0ea21b022c37586ed051d442e0fc8390a0f307dc83c510781161bb4883510981161bb401d803d1896319c883c0ef039e06da882c16702c6317a3fac7f50de5440e37586790ccd440664c861b194143fe7fb8c1ca1fb03a487350fb809201ea874c46308be43a2869c0d721a543e6077908ca0e703040619072a1ef43dc87c8c39037a30f287cc1c7037e317287bcc5f1926070c62150e1a1c231dc0f18c788eaf1fc43ab50f5809601ea879c6eb19ea409467950f18dd6108421c842721df00ec04d50ed8fc61d3a862c6eb185a4094615407f8dda1bac03f8083010a325c66d81f92189438e871805f0dda1bac09f814105e212f41c583930426159c2af8ce9098e15546708be7204a186c67150eb8dd6118423290e999c6409467050e780be02ec84e8144a1c7038c07490e28ed320043b450e5874a114a871d08d192d2c4e17b8b1288731bac04790250842313c21c8d1ea1c307940f58c92a1bf338c2dd8d1ca1bb1fcc38a4fe38dd6325c65085bb204a327a3efc6990de63f8c3ef50db9a3e430c69a47fb8ff61bca86cc0510155435e0f181bf0176026c86ac71b0fe21c4a869c089008e02aa850c0670dee4284868c6f7008e01240ee472588c2119468e470981761c2439250cf8e3e02ea866c7e30ef5432e030806319c141fe04486eb20fd43261d090c7898e0f3a862d06b00620a4a861c4e30ac9430630d83a10a7a106a83cc08b20f142fe8128d22a17b1cbc09f50bb81c603a48468c98a17303a480e50b780963fca85ac04b09e142ce0258078a163012403a50ad811e031a855d09d0175407680e80baa1531f8c397509d8e5e1f8c38f501d8e42407409f508fa11e32a40f98c76a11f07ac0f78c8ca10f186c643507b8106021464c4ccd8fe21caa63ac05f211d1cf63e7873c873f333461083e1199d011610c8085088610e468d8d31008a0e7c00b47898b660f3a139c39304190006139870500d2336400090a904ce4272382c27321551c061c982f1071509ce00082a304e51bf60f5813e82c3019403a400184e61bd40b0808d01860004154416198b209cc66280cd01021bdc37a90ad19fe0aa43c48001018a08040fe81f91a92324465681db037e1bf40af816702c242c237ec0e900be41c483d86eb0e0a02ec1558ced04a2)) (q (ReplayFast.packedGroup 6 0x30c02e86ed0e361c7c3f887e30e261d14397813f218e038c1c981b703760afc883829501311df6123816d22ce096412381f903c201743be8003221204fc15690aa8efb459c8bc8259048e07e40f080c50186017437586ed166206dc018803301c6109409f87310f9e1c843be80bb055a0abc1298d051a1e16cc2f090c91a05459e0659166966345e41238197127607ec0fc907903c2017437b869b0dd61bb4352917b22ce441c05d82ad055e09ec65a8d0f0cd6199c33e85e10afe341c2798d030ad6131c598510784b2091c0fc907903c20174353869b0e3e1c843f187cf0e5e04fc072910722da0c5458651079886441c62f5167832e24ec37580d101a632f4621907f22ce32ea8bdc1bb03f245ec14a8399036945ee065917904b2091c0fc81e1018a017404c87170e2a1f8c3f9872f0e3a050c05d84bd098e0ab41578d031a1e17841eb5179a2a2096412381fb03f2078402e8d0b198233ec0688085055a45e405d871b0e3e1fc43f187450e5e0e5c863517983f6030c375916922e334b481284251a460e941f08d1884b3091c0fd81f904b20bd468551698dd611742308d231a920de62f0866a84b3091c0b981f903c2030c02e86eb0dda09648a98cdd1962059c8748c6319be336c8868293052a00c401a81b7084a06ec671808706f21fcc38a8099223f456c62343798e3a1d1c05d83790419337e0b990e9048e07e466e9153032e24ec0f0805d0dd6021415680bb0e3e1f8c3bd8cdf19c6186c676866b0cce16cc8648ce10b9a33ac1ff867d19c9318e01d803d188e441c6314cdf82e6030c3759025084a33841d283e119bd43a637590e884b3030c37582591a97117c233845908c641c433585e104e634746928d1f084210dc1fc8d1084b3454412381f904b21ddc3bd877d0fe21f8c3e787130e3e1cc46a5916919de447c1578d0f04d609cc686516b856a33fa8b4c2f5048d459e30d91211989352e12381f91a960bd46654d4b85e203143ec425985e2091c0fc805d1a960bd412c4789818601b43758cd1204a10941d2839e84b3031406186eb1a0a40942128d03006a0e6c263878904b1352e8a88247032e24ec0fc8d4b0c36439617a8cee9a970bc412380c500ba094412b821d0b6643241bf8d2719b217541358d4a86ff17841398ccf04d63492123c37f05e2091a641c3a507c2320a1bfd07903f632348b381f9190205cc63e915118fe0ab463c80d103c2017404280bb0e461edc3e887210f9e1dbc06290e518f6087412985b306fe32442e785e1191e0fb4642437f83c2030432f837f0cda45961c982c4a1cb41e40fd8c8d22ce07e4640817318fa454463f82ad18f203440f0805d010a02ec39087cf0ede065c49d80c101861bd437586ed046209ac64782731922186c1bf8c870726108421282bf00660aa405481b684e71bac2e7866a848f41e40b98c7d22a231fc0cb893b018a030c37587d904a2095c63d803504d610946478c870b9e186c6484173832e24ec0fd81f920f20784061805d0d4e1a6c37682450636091c8728c791902323406882b122ce45a40b980bb18761c6c38e803b0fe21fcc38986ff04ba31ec8a68c7f043609cc0db81bb013209dc572515d88ce41c2872c197127607e412e826522ba4394665916b1a194396060915d058a09741329171048e41e40fc86a70d36091418d8197127607ec0f0805d22ca021410d91630f9e2c348bd861b21ca45e48978cd4a2f707ec661916d1a9219ec6a34cc3998619ec66250e580ba09741329171032e24ec0f081fb048e41e40fc86a70d36091418d80c122ba0b148b291630f9e086c04280c30dee1bd4375861b22f234b46a38421084a1a1487251798562091c83c81f90d4e1a6c122831b03c20174375846701762c3438f87e30e9e09342dd916d22ef32ec8128cb8a2db1d2c39881e1018601743768167027e050c0718555036e06ec10751658dee45cc8b2914d19f645ec67e51658dee335466b868522f2334a8aec25d04ca45c4123907903f21a9c34d8245063607ec0f080c300ba1bac376839322ca0ac48b6917322ee332466a915b0526311410b808122ba0dfa8bbc1fb0dee453467d8cfd22ee45ee3428cf722f315fc2b58b10a2ef45340f080c10dd60b0c33382a319fe3124233808101760dfc39091758f9e1dba8b9ccb3229a32ba8b8c0c101a2032c0698caf1986310c65e82a322df1a14161516d8562091c0cb893b03f6078402e91630f9e1dbc1bf50c783c2030c02e86ed02ce431a8b2c247032e24ec0fd81f903c2030c02e86ed196a332c0688167229a33bc8b187cf0e621d2c863c13f041a038c8b24247832e24ec0fd81f903c2030c02e86eb048e0bf465a8d0b04ba0994124824b01a2059c6658d0d229a33bc042916b072645b43338d0f08ce186c05d8d050e3e409421287e31a060e6c3bd90c6a2db19ec3428d0f1a0e119c2b59077817641dc109516ba29a33bc06080c30dee1bd437582c5225e19ec3428d0f0c363414894c42121ca1092123d07903f632348b381f919020ac463c80d1032e24ec0f080c300ba1bac376916901761c6c3f8871302e630ec01d82472252316c07781b70376026c04c8427052a10848868c8718fe10ac30d8c8922423242123d07902e630ec01d81fb191a459c0fc8c81056231e406881e100ba45a405d871d0fe61bfc38d87f10e8a) (q (ReplayFast.packedGroup 6 0x119c0f0805d010602ec39087cf0ede0be48128395197a0f9c65c4395a1de01fc37b857f0dd6030c0fe846703c2017404180bb0e421f3c3b782f9204a1c6c3f887130dda0e541a5837d16862cfc104856b21e216ec67243959a0e0f9c68142f983c21bac88382f91a0a14f417fc61b17cd0be637186eb0dda0d2c1be8b3b07022d1c1ca853d0a7618643098ce318220bfc17c87dea20f1bac3769107196944a630d8b36a22701fc0fe90ef00061bac37680d10196034c6498cb5198233146218cbd22b641fc659910799760d2c30d853d166d01fe03f826118f943be03f80030d4e1a6c376820103fe0c6c6408c7718fa097463d914d18fe0d2c877824b15c943be03f81ff18fa09946479109000631dc1008c8104ba31ec8a68c7f069643bc04182b118f203440f0805d0dda444c8838b42a2273244351869b0dd61bb41418b410eb217bc3f990250e3a321c23080baa2131bac8ac51078d461a6c3758c910bde186c8128c86a1df030c37586ed042e086c1498c7ea1d31bac230846522ed438e30d8ceea18f080465a407f84c201fa7f1c16d22891d2e14a827c8cb31a14162407f80fe32c20b9c6ed161a0dd459d407f83c20174068816702e608041308ce921d21964676807f19b6453432d407f80fe0abc05d871b0e3e1fc43f187450e5e438a32cc6eb073f199c33d826d19d5091e14a907282e705cc0b38003073e091c64d80e9226e06ec631424783c20e7c3a5817302ce0344061805d0dd61bb4158825d04ca091c147865901d2451489b872f037606fc3f1876d06f60d2c62490d91991196600186eb01861bb4147907b03c2030402e893b19563264161821b0d0a19ec6518cad08b6186c05d8fe30e3e43b412642478e960e7c12e813b0d4e1a6c18d817300061bdc35186eb0cb224ec64a914d054632640ed82470572199c65691010c3640947f185ef162919660f0816701a20ac412e805d0dd6020c0749145226e1cc439781bb0f9e1f8c12387210eda0ae405d837b0cce0d2c0cf8377160e1964584474b873e04ec001820302e6059c0f0805d192e33748a2874b0e5e311c3f1876d22b6336c156877d86960dea1cfc2f7073d1d2e0018c97010605cc0b380d103c2030c02e86eb0dda06fc106856d0e960d2c3e78cdb0e320a3c14a803b013115b60748083166206920b9c6ed072605cc178838b0efa0bf42b68c629a97030c37586ed042e086c8894c638276000c1018d4b1a0e318c68083e107ee340c68484d30af2157a6a5c3e707fa352c68184d31a11318e0018c9b01d2020c09d820302ce03440f080c100ba318c0a0872b0fe21c4c3a290c7041e159c23f8427088643bc62550c78182030c0de81bf18ce312c0278cdf888602b2631c0c5097a157c2bc8d09097e318c681456d80061bb4178838b05fa326c074813b0406059c06881e1018a01740dd856d041e1d243f1872f028212f42af8d4b1a0e15e468484bf07ee337a6a5c0c507ce0fcc66fcd031a02318e1d183d28adb1bdc00181db0dda0bc41c582fd0276080c06085670abe15b468484d31a060f841f38d011a0e110c23f456d8ace03042b68d0707ee11fc2218d0096631cec39c87e30fe61cbc3a38141118f083c25e85670abd1df61c986ed02e60bc41c5839f85ea33720b9c39302ce000c0f0805d02e6091c64b91450e561fc4389839f0cb7099c663439f8006325c041839301a2030486c82bf188e0a5412cc03b0cb5091e00180c101861bdc37a86eb048e096449d825d192a453413282c519561a1433d8cad2252440212cc05d02ce07848a287310f9e1cac3f88713048e09641cf47518b6619aa1cfc0d10182017412e8265057e0b1414a8751073e0acc1bb867b19fa453466b47518106030c37586ed042e00141498c490cb706fc04c439f8e42020c0f080bb0ea21bac376824d0b6619ac1bb865b17ce2d1c0cf8a0886ef33fc8a68cd884b301740b381e1228a1cc43e7875d0ea21c8404180d101821bac10d82ab017609342d982bf0cd60a5413f827d22c6196c1a582011a1d091e0b380d103c2030402e82590106451439887cf0e421d443ae825d04ca456c15f82c5225e0a546648cd704360aac33d827f0176093432d8cd882e70e4c00186f703b605cc12c80830dee000c0ed805d02ce078412c914504ba1cbc3f1873b01d206ec12381a70a7a456c8978cd5199208048af8cca84b3000c12e9130848f1bdc00181db00da0974123912f19a1091e06186eb204a108421e912f073d05ce37b800303b606ec0b380d10276078402e86eb192e020c07491450e621cbc3e787e30e421cec0d281a702e6338c812907f19c20f9c672417381060784353869b0a7a33a4100831b19ba400c1bb84110175000e06186a70d361bac376907903f207ec0b9824704b2000c18d915319d232c46318cdf19b644341498295006200d40db84250376338c0438b0d22da456c3e78c470e320262001c24703f641e406186eb22a245e43be8d4b00051df637b869b0dd61a940428081010e32cc6248cf521e6409483f84c709e615fc67b856b118d000e8bc915104b2091c0fd81f920f2078402e877d19de32cc0688167218e02ec38f8b310fc6000c85e50c7a2a232cc37b869b0dd61a9415a8cff0cd6199c33e85e10afe33dc2798cf30ad6131c5e74b31848e4544659816701a245e412c81e10182) (ReplayFast.packedGroup 6 0x31846648c45048e09f20b1c0eb0dee058c2b3857f03fe130c62f819d000601bc8a8907b22ce078402e915f22d602ec38f87e30e5e06f48bf8c5b0916304a261c0eb0dee058c2bf81ff0ace01bc8a8800320f6457c8b5916703c2017405d871d0fe61d640cf871f0fc61c843e7876f193a337c0ce81bb0e5e460465784c31826317e1f38cbc982703ac001806f22a241ec8b381e100ba457c8b580bb0e3e1f8c397871b0fe21d1437181c102ce451410982f107ce400c69e8cf71826184c30c82fa82c701bc8a8800320f6457c8b5916703c2017405d871d0fe61d640cf871f0fc61c843e7876f01d6327466f819d03761cbc65b81ff0abe12f4657917f18f2317c0b18140a2ff06f48b28c5a995f000c037915120f607848c09165188632cc8bf8caea30331fc61d8c7b22ff41cc3a5c2190e95459602e81670281337e0df8cb3195e086414b827c996f457c8b3800300de454483d81e100ba45ac05d87210f9e1dbc075819f193a06740dd871d0fe61d6437f8373018a030c37b86f50dd61a941018cb7037a06fc8bf80ed189a459466f918109660eec2128037089e085c8398017052a0e8413e8cf4a30303b435382e9026d45fe3768c7118e645c62b58b3ea2cb1a9c0768185189a0ba40974cdf8182030c3758421015a314429e8c54989b015c02783e1189932de037915122be0dcc06186eb198a32cc66083e1220e32dc1d28424993b01bc8a8916b06e60f2c0f080c1018a1bdc35386a30d36087412982510bca0bc41bd8393058a182418a81ff02a6052c2bf853707d60f9c69940eb800601bc8a8907b22ce078402e915f22d602ec39087cf0f6a1c7c3f1872f0e3a1fcc3c387390e361fc43a286e30dda32748bd916519fe303c67a83a1196645c466f856d19f614f420d8b3b034e156c30b861106920d1c07584c50fbd337e0379151037606f4632804f19be45b28b2d15f193a45ec001806f22a241ec8b381e100ba45ac05d871d0fe61d641a5916504fa0a548bf5165a2be32748bd834b000601bc8a8907b22ce078402e916b01761c843e7876f07960304062821722a245ac351869b04a609442f282f10d0a45941bd517fa2be32748bd834b000601bc8a8907b22ce078402e916b01761c843e7876f0796030406286a30d360b0c8be86850bc945f612b82bf05e20e4c1bd517b80de45440019179927645de8808caca2e7186c20d4cdf8182030c66f456d800601bc8a88c9903c201742b6517180de454465980031932078402e86f71892076c0df89fb19f615b60ff8c7f02ce45142b68375041927ee29e89faa2d70ab48b54c9d80de454406186eb084210dc83f8427193a45b61f08cf0993b459c001806f22a241ec02e82ad07c23274626803b21ae32da8b3d15f079601bc8a8800303c20174232846308ae1c946568cff0002352469e907f1a1e07fc62c834b198a32440df916382ce15b28afc6eb0cce19f4037827304da0f9c69d515982da05028a9d0c7198144c630d8b4686f31bac1bc4301855a0d2c00980150356104c14142fb86020bec3ef5115a04a34b2889c06f22a233bc001907b01860174375803f0432005c13f839b0c36445285ec16701d21f8c85e50f182ce44da877c16722891c963928d2708ba34c266bcd0b03fe32021cfc71b017501fe83f8d0480df01fc375839f00dd01fe03f806f21de09948848d4680ff01fc12e8265000601bc83886550dd6199c66b8cc2a0e344246554cd780de43bc37586670cd61bdc351869b0dda442433e85eb19ae15fc69d9025229a15ac6978cfd0a7a0d2c59a407f80de01fc0fe910904ca3432037c07f03fa01bc68dcd1b05660ad466e4d1b99da0ac4687406fa22601fc0fe90ef01861bac376806f19da33146878d491a3633fc149821f04ba336268dc003195a020c0f0805d20e202ec38e87f30eb21ce406080c30dd60d2c10d827d052a41d40d4853d1a6240942128d27074a0f8468d406fa22601fc0fe90ef00061bac0378ce91a1632a48788cfb069644c42308465217f42fc6965131a1e233ec10d80031952020c0f080c300ba1bac05d871d0fe61d64141861b22e143c606186eb0dda0a4c17cc21f04ba3352037c00301861bac037893b192e0be48809025084a327c29dc3a5072b0f8464e42f9800609668a6825d192901be0378259196209748b9425988ce444c0f0805d010602ec03782f90e421f3c3da871b0fe21c4c00180c30dd61bb41ca853b21e214f467a828f22b60a5412c8c50a1e3078406080c50d461a6c2ad8559097a159c2b590f119e633dc1eb84830d0a179a878c0030dee456c8a681db13f606fc606c25d188914ee37b8ce319b614f48ad81db188e06fc4fd439588ce444c0f0805d010602ec03782f90e421f3c3da871d0fe61e1c03f81fd0d461a6c37186ed079617bc1ca8c0d19ba338c29e83a108362cec2ad8be30b0a18441a48347098a13043ef439588ce078402e808301761c6c3f8871301861bac37685bb072a0a3c8ad914d052a097412c8c44872b33d429e8be285f3030c37586ed080e109401a83a5052633c41f090f280df119c88981e100ba020c05d87210f9e1dbc38d87f10e2601fc0fe80c30d461a6c37582f9204a108421285ef084e0e541d2846920fe14ec0378c4f037e43c2037c08300ba01bc1f090d7189914ee65c83e1196d0e56375807f03fa)))) (q (q (ReplayFast.packedGroup 6 0x1c743f987390eb20bec81283790ada1d6c0d2801101d20a0c8438c908eb7080c022856d0e3e1f8c397871b0fe21d14100855303c2068c1a588c68adb1c7c3f1872f0e361fc43a2820100de4544677856d19650bee6428cf31a0603a48a44045840607fc17d837f008a18768748cc4808b01bc8a880eb0c2a02e40ce819f0376000c83d81e10182031402e81bd037e011422d84610872321c6368c511a3a43648398cd1052a00fc10c827d0eb61f8c381872f002e45941cd84bd07a501160df80b9033a067c37586ed18be41d462c84550822102414a82a31a7a2c941408cd9008a1d6c30cc7e30e051856879846119fd0bee101820100de45441bf82fb0c2745ac65742fb840608040ff837f033e06ec075800300de454483d81e10182030c02e86eb01761c6c38e871f0fe21fcc3f187450e721d643c3872f09861d2c81282fb198a431c65d83010c36105c1408427012e0a540588c4285f706740cf81bb03fe0804075800300de454483d81e100ba1b8c0e081bd037e316c0b39165228a12f424582f10abe159c10986150c3a184c30c861b1a0a304417d461da006318a30ac2f10dc630546878c5f2006187430a82fa98b7316c61d90d923011d2e0dd8cb9037a06fc6358c4f21b241cc3a58cce8987000c037915120f6078402e80bb0e3e1f8c3978cb318fe059c872914486ff06ec075806f0dd619ac1bc8cb9037e313c86c837e840703ac001806f22a241ec0f0805d0dda058c6398c6504061e2400082af01761c6c38f87f10fc61d1439784c318d232346418cc098d3130c037915101d6058c0018c6504061e2400082af18e641ec0f086eb0a7a31d48128cbb18d2321a63ac0eb000601bc8a8907b03c232e46428c6982ce31d2261c00300de454483d80eb18e6078402e816318ca080c3c48001055e02ec38e87f30eb21bac0dd819f098631a469144c3833e06ec001806f22a241ec0758c7303c201740b18c6504061e2400082af01761c7c3f1872f0e3a1fcc3ac86eb0a7a32748128cbb037a06fc6368c5121b241cc14a84c2993b14f40ce819f03c21bdc3768cb9190a34748b281bf08721554234857f167d319603780eb18e645440b1800320f6078402e81fd03360d2c15680bb18ca1c743f987390eb20694008827d052a000c037915120f6078402e80bb0e421f3c3b780c106fa0e4c15f4c738dd631c48ae8d2322d24452638c6eb0cce0de433e8d2308b2347a632c1bb00de4544075816303fa066c156834b000641ec0f0805d0dd602ec38e87210fe61f3c3ac876f0f1231946918d4918d3330481281bd037e34b46398c550c3641cc14a828098cb066c156834b0dd614f462f837d072e32e4812910698bf1bac837478981d601bc29dc6eb0cce09cc1bc867d1a4a0ffc68f419b8dd6340c68590250a7a34120b1d0f30a7a33ea075c16303361bb459d819b18d203ac0f0805d0a761e2410090c722c632023c4cc6922ce457c001806f22a241ec0f0805d0f12327405d47898a761e240748c708a7731a48af819d0a76080464e8c5e8337066c63480eb22ce457c001806f22a241ec0f0805d19aa337c05d8cb707961a6c35284f3040631940004cdf98d203ac001806f22a241ec0f080c10e361c743f887f30e8a1ce40d380e9190231e41008c8d02f6083c2b3856b07da32242418685191d33560cd8c6901d6459c8af800300de454483d81e100ba068c3c480bb193a32de1008caf99de0abc6874c9d80de454400180c30dd6080c00082af19f614f467a8425074a45b23c4c0eb03c21c6c38f87f10fc61d1439787890aa60804463d0c719ae059c46391648f131c7c3f1872f0e361fc43a28c6901d6000c0f0805d0dda080c3c48c711907059c380c20d0e024512638cc6901861bac646853d190e320c2124c6981d6459c8af800300de454483d81e100ba04ec0fe8cd719de343c15780bb0e3a1fcc3c38c6921823412634c0eb01861bac21283e1074a34020cdc19f033614ec100915f0a7600040fe83cb00de454434d86a509e6317c632c2af18fe33ec630c4c7178d317e29d81fd00de06ec07591670006454483d81e100ba02ec38f87e30e5e1e240df8c4d22ca131c62a90d904ce3352626cc3b21b2099c63d478983c201748a98c79098e456229dc1bb01d6459c8af800300de454483d81e100ba33bc6878cb5055e06f40df80bb18ce312c38e90d920e61fcc66582950dfe1d6488940eb81d6058a261c00300de454483d827d0502086466c861b0f11058e8af800301861bac8bd853b084903ae261816301d6000c037915120f6459c0f0805d22be45ac05d87210f9e1dbc38e87f30eb21ce406080c50dee0d2c1f081a5002203a413e829507da0fac1f38d3b1a66322468a917d058607fc304857f189a039c6384c4d895e061429c4c13884e10820b1c00300de454483d916703c201748af916b01761c743f987590e72030406181bb02c6304c87b8c4d06960f840d5801101ce09f4634829500a602aa626ccb3037a3192609c163037603ac001806f22a241ec8b381e100ba457c8b580bb0e421f3c3b7871d0fe61d6439c80c10186130c1a58c9d0356337c0088c4d04fa0a5405583e718a5130e075806f048f45441f38cf682c706ec075800300de454483d916703c201748af916b01761c843e7876f0e3a1fcc3ac819f193a337c0b18005007e) (ReplayFast.packedGroup 6 0xbec81286a30bde023c376816319b616ec5a1819f07ce01bc01d8c1301351d2e04780830dd61bb467f828f05260a5401a821f08463364213891f007e027462c42fb8e96011429e8d3122ba07bc041800300ba1bb44478cf5055e318c682839105e2313405d871f0fc61cbc17d4c6399ea1bb41a5889d1136316e07080c6989b034465d47899a621a8c34d86ed0f11223e29e856c8f1317bc86f8b428e9714f469480d3008a34c48ae81ef0106000c02e86ed0ada33d415780bb0e3e1f8c39781a90e9634141c882f1061218748778cba8e970d2c69486f70dda15fc8b88cba85f7098467183091fc618720d1c2f319c5011638180451a6a1bac335804507ce348c1bc85cd19d209946a340458e06011203fc6eb05f5011600186f70dea1bac0d186eb0cce011403f853d00061bdc3768d051a520e341bf857f197610e62b5888e86ff424481d407f8e0601fa17dc08f084a00a417d407f80061bdc37a86eb00fe068e0478421084a00a43a5407f80fe0ab40d1853d03de020c02e86eb0c3a34a4069845901761c7c3f1874f0cd616cc1f38d1d06f2338c17e821b0499068e375912103450bee375808f18b610820d1c06700061bdc37a86eb0f12068a13cc3a501b2114a0d1c53d0dd634a433583e71a3a0de42e6827880ff14f417d84c306fe43ca022c19f034601fc0228c8d00061bb421c8d0b07220e34178839321e2330238ac029018d011602287038dd64482022c6f50dd6011404784210dee10941d284530052318a022c0450a7a01fc0d1819f00061bb430e8d0507220e34178839321e232ea03fc0030dda01fc21c8d0b07220c241308ce888731bac376834b19f60be6046912705260be467442799a5e0994671407f8dda019c022807f0336000c1c6853d0dd6313404780c7057a199a03fc0450a7a068c0cf81a10106000c02e86eb0796118c21c8c6708d231b403f8d05019600ec0478421084a109c1cd809b0e2e1c543f187f30e061c7400b8279017531b6351869b0dd61bb488183910cd60c242f54c67808a1bd4375853d189a023c21086f7084a0e94229806718c7000c3804c4d80061bb46828391061206a221cc06700061bac626843919ea023c210866718b711e40634c4d80ce000c37b86f50dd60bec3c4c08f084210943a5c3a508a61c0606c80c68adb023489381a984c2338a022c53d0dd61bb41a5804502c602348938293043e06a4261c6ed011a1bac1498035084906a60d48ce2808b0d2c1e586eb06fe11a421c80450ccd10e6351869b0dd6023489386670cd619e42f5437f8a7a1bdc37a86eb0dda0bec0478421084a00d41d2845301220f9c149806e85f71bac3768cf5011a449c1498ce3043e06a612e8cd081d71bac33383790cfa347a03fcd0b1a0e312c29e807e80df33ec6248cf70a7a41fc67a40458cfa33da001c07100de000c37580eb008a327c812837922f5011602280eb000601bc8a8907b03c2017437586ed0e0208040ff88c706fe10e417d9025098606a439c87f30e3a1e2405d41a9834e06a4074834b1901130e03780eb0402231c001915120f6078402e86150ada02ea21cc37f0e02080402280eb0dd61bb4261874b087240943c4cc65221d10e66938cb90e4a116c0df84388e9706ec261837f00de03ac3808201118e07fc022800322a241ec0f080c100ba1bac05d871d0fe61ce43ac878718b61d2c812878901d206ac1a58c6319691e266408c87060245ca3a5cd0306961d2a261c37f00de03ac3808201118e07fc8a8861509850dfe037870106f20dfc17d4701808a03ac001806f22a241ec0f0805d0dda1e2462688c703fa00041578cb318fe42ec0b38c67034e1cec39c87e30fe61cbc3a3870098cf01bc8a88c4d0f1203ac4638001055e32cc0dd8c6c989b1e2403780eb18e60114001915120f6078402e86eb01761c743f987390f0e319c0fe8001189a069c00980e9190a31fc8128c9c989b000c037915120f6078402e80bb0e3a1fcc3c380450dd631d46419025189a004c0748c9da2e6321a626c6eb1906409463a800300de454483d81e100ba02ec38f87e30e5e1c743f98787008a313463c8cbb02da45cc0a084bd1939313637590250376000c037915120f6078402e80bb0e3e1f8c397871d0fe61e1c02281bf189a459425e8c9d22e6314486c826719a13276062839b07a5320e0dd80eb197206fc62790d904ce333a63ac1bb00de45446598c6d837e312486c82671991319e39087cf0f6a1c743f987870eb21ce483d81e101821bac63381a9034e004c635834b1a06343c81291731a0931ae39087cf0f6a1c743f9878721e632cc67d8415084e15642b3856b08fe33da633c1e10182030c37581bb1662316c6348d03196a40940de81bf1a0a319c625861b009e106421380ac98d31bb4632c34b1675316e6628d0f20ea0d2c14a81ab002209f2598ccb319f61564104839916c51d6e1a586eb0dda44c230ecc8d0a7a321a101cd490a7a317a022c0eb00de07843758203040207fc02288c70eb6304417d902506f2443c1a58c151662187260acc9108c2321a598c05d22c50bee0ff820101d6000c037915120f6078402e8cb9190a0bec0748167166130468a88cf306f21852463c8c7055a0abc68183791a1d231e8a88cef19e60de48b5475b808a080c0ff820101d6000c037915120f6078402e86eb0176)) (q (ReplayFast.packedGroup 6 0xc061fe8d20807f00fc1a581ed008a020c001805d0602159425e8c730812347403590c309a6321c69580e902de050439787e30e76069465d81bf18a202240ce489385fa2b92204c045007e0c0463980030ac20d2c37586ed08c211542048411164a224c44a8c8301d634f466ac477018d320e37586ed112a224c00183730d4e1a6c65b8725190633b486182fd06362b8a65bc6a30d361bac333866b033a247a639c3cb08ba115c39287031a510c0601f82ad03da0114041800300ba02ec38f87e30e5e0c04639875b1a3a430c643856501d212f4269814102de34aa639c301007e0ab404181ed00ba02ec38f87e30e5e01140018565097a32bc29d8c4518e601bc68e90c3190d32be0018565097a01746938c8309a603a40a0816f1a8931ce022803f055a020c0f6805d01761c7c3f1872f0e3a1fcc3ac834b188a086c141840f18e5327686d8c889907349c8618c9080df07b4041806e98e7017405d871b0fe21e4c1b980030d4e1a6c3768c7318ea349c03590c3033a0c6c64882fd10d131d637586670cfa19ec1328d3a98e7000c2b085670aca1bac805866d07fa199c6a284d31a4d0c0601f804500060c043ad856118db0fac1f38d2b0af234a2180c3011a621c0c1f38d2898c7199c335891f8cf617aa180c03f055a020c0f6805d01761c7c3f1877b0e3a1fcc3ac8739008a0c041f386148fa315e41f58d448c2b000c02e86eb0aca158425e83cf07d616cc3358d3d0af2351201fc045007e023c3758425006a1bb414984070fa243ca01fc0450006247c631803f08ca1c9430a806b011a067201fcc63056a07b402280830006017405d871f0fc61cbc01f9151181a33cc8618c7f0aca03a425e84d3028205bc67c4c0da2a21f46001856107d60f9c3e8403f98c60ad40f68045007e3032622c00300ba33848618c7d0aca03a425e84d3028205bc673407f99ce15e4672403f811a020c02e80bb008a000c37586ed229a456c1478293052a009c10b807f033a00fc68e419d8dee15942b080c709a603842c1403f8e3a1fcc37f871b0fe21c4c041805d199e313c01f819c80ff020c02e80bb0e3a1fcc37f871b0fe21c4c622803f04ba338c62383a100fd311638e87f30dfe1c6c3f88713010601746688c45074200ec03fc07f0131303615a808303da017405d871f0fc61dec0018cf519b631b467990c3181a31fa636c00300ba0e842dd83cf097a1592631c045123e0dda606c56501d20bf425e90e686ef33fc046912719da09741bb491f8dd6247c8a883790cd633cc2e783ed19f9247e00187148fa333dc2bc8cf88e2b15942b0865b8dee1a8c34d86eb0cce19ac33e867b0bd6102e269858280df03a417e90e6808b01bc17d80448703352415784650106000c02e86ed01761c7c3f1872f04c233a41c882f106120df666090ef19190bee37590251a460f841f38d191fde34d2022c06f008a034466042f98b762d02022c04500de352469684610106065c001805d0dda0bec68582f919f60abc1308ce907220bc41848cc102f6423c85c861c85f31bac37682f885f701140378d4905f645443ad8cfa85f701140378d4908c2020c0f6805d056a02ec38e87f30eb233a417d8cfb0c360d2c10d828285f701bc0228d4908c2020c0f6805d056a02ec046871d0fe61bfc38d87f10e2601bc041805d0dd61bb48ad828f0526315414a8217007606766068099081601fe0ce801680df000c17d8c63008a457404181ef00de0bec03f837d18260abc02e80bb0e3e1f8c39780030dda091c1c0865b1a0e0e4444d82f10612197e0bd91451911196e00182470dd6409437b86ed18d90e060018247010607bc157805d01761c6c3f887450dda067c1c08d07071a226c1c9891e8703017405d871b0fe21d1437590250e290df60f78083069601c4156827122ba017405d87230f6e1f4439087cf0ede01a432d838106fa0bc41c98c7300d21bd432f866d058a03643ec82a9058131ce2d9825680ff0bec001807f18c70344069889b848e32f203fc04522ba020c0f7806f00fe304c157805d01761c7c3f1874f0dd60bec81280030dee1bb4123889b18c631b61f38cb90afe45c2631c08303de0abc02e80bb033e318a633c17b0425226e44d8d1e98c71c6c3f887450e2b000c1f387150ad632e248fc17b0419091e04786eb048d226e157800300ba1bb46728d07043616ec1c882f104991c563768d03071a0e4c1088cb880ff011417d806f0696196c37686eb168e1a6c81286a30bde2d0c32b8b491136023c00186f70dea108421280c700fe09e232dc6eb204a349c047800307ce34f4123c0e10e2a1092037c6eb05f64094001869b0dda1a94123806f22a2058c6778391071a0bc4184839318fe13cc65980e9098e43c40cf8b3280df223c022824718260bec04786eb0dda01bc149821f123e0acc32d491f8dd6023c3768293006a108c213821f051e0a548ae81ef0106017405d871b0fe21c4c48f4c138002343a447c26119b51d2e87b89d4848f0bec037874b22a2058c1238fef22d901be04780030dd61bb406480cb01a601bc1498027018d1d2e02283731a361bac17d808f22ba07bc041805d0dda02ec38d87f10e261d2c447828f05260a5401a821f0846109c48fd15b123e303601d809c923f3034623488f808a457404181ef06e6346c02e80bb0e361fc4389869b0dd6) (q (ReplayFast.packedGroup 6 0xc042bf8c1306f2199c65c837f05ff15ac46a416f80fe01a401f80830006017437583e7118e02ec38f87e30e5e0bfc29d816f1826342c6819025033a1cac682416fa2a201a401f80030dd61bb42ac85650ac232bc204816f06962cdc445861b033a34720b7c4bd00ba33cc27184d318fe33e4074816f0281156637586ed1a4633ec6a49025069644a469642ff8106017403f83e7118e02ec8a8803f0dd6228c2ac82fe914714ec03f42fb807e020c6a48cfb05f6322c69645598e421f3c3da807f22a200fc2ac456d8856228a1bec05d06f90c06041805d0ada0abc05d871b0e3e1fc43f187450e5e3f8c180456d80ba15b46598c7f217a1d2264ed1050425322e1d0917287030e0467d4301860231e2641c6ed16750bfe6778d031826409417f8d048ab31bb459d8559069615ac6594c7583da34ca633c1ed03de342a627c4690dee15ac2bf8bde988b32d41568cb280ff01fc0019091007e1bac622826119ca03841238703018e338c000808d11b2186c66d4c4580fe000c01f86f708d2421c2bf8261196233a42b58bde8adb32cc180c56b18cd01fe180807f1a0e038401f80030dd61c0c609856d1a0601ac8128c159a0a031c395c6eb011a438c46c456d982633740bec6a30d360f2c63a407f860200fc00186a70d361bac0f6807f02fa15942b087150ace15b43e890252186134c18d8c1502e61cac87582fd16191cae0368caf1a8a1cac65f8cc50fe2423a3e8c0030ac21c9468f8fef0af234441fb8d208adb000c2b083cb08ca1c9469e8fef190505f6375817d22ba35242328461222a34520bec6eb18c6199c812867d1a6a117c694407f83da0c04041800300ba15b438a8d1b01761c7c3f1877b0e5e1f4403f8c450ada0c040f6808300ba000c01f87151a3602ec38f87e30ef61cbc3e8807f0e361fc43a285610ace159425e855300da1a9c34d806f193a15e40be90c3063631e46458173042505f665c8d2102fa083c12e81bb037e333c86c8c4e8fa3000c2b08d3d0fa232ba63ac5ef19cd15b6180803f000615b467280e111ba196e46f80c68adb0c0463a803f0dda196c63286eb204a0f2c03580032182337c2b690f2a18334d467d907381c2427266fc06b007e000c46f80c7032e1bdc07080d919be32f40ed89fb837e27ea32dc03f00061a8c34d85ef0cb6345263ac6eb0cce19f463a8ce48cb7196c673c5bb17c5196e01f86ed18ca0dda180c65b0602115c22d845519ce317a180c3010cb6020c001805d0aca339c25e8d1b07ce41ca85fc7f30f0d0c0632d80030602115c22d84550e2a317a180c65b08d2000c37b85650ac21c5468d840b0601427604680c68603000c2b284bd07ce33840378c8509ae0c0283ac08f0841196e1f38ceb0cb6098466e4ceb8dd6116422a90be8cb707b401f808300ba33ac68d80bb0e421f3c3da82610cb53456351869b0dd61bb469385ef17c62cec5f388dd0cae0d2c5f48c4319e533ae37586670cf609841ff8cea98871bac376808d051e203e15d80c68cb733a42ac856b1961066688f8cda808b312c8ad8cee807f000c01f8045019203440658cb51886022485240458cb634540cc8045000615842b2819700da1bdc376907507220c2484e857901c2322c0c98d0f0112203c0ed819f100d427637b840b1a3d41d60cc865b1a2a03ac00180450ac2102401f910f20e9423e3a282128cb7196c0cc8045000615842b281970dee1a9c34d86ed210e15e4070839121220c5c06384e3029e022465c8d21189e076c0be81bf100d196e32d8655033200fc3758d03211e4094887465b808a000c2b08565007e196c6094d15807e011400185650ac2066468a853b1826116c8a88469097a020c37b86ed213a0e4417883091a6642ee2c184d319e6321415790fca13b00fc0cc8d150a76304c22d9075918e41d268ac469008a000c01f8d151826116c843908f9a3641d2843c5610aca1bdc353869b0dda0e442c184d7062d41d60cc80450006159425e803f01060174839cd032186134c6408d0901d207ac0b7906f817642740a04d15808a339e23480030ac2159437b840b18c506661e58045000615842b2803f0106017434d86ed0d4a066420483e71136304c3928d01055e34cc05d8d151a0a339c6944d158c363452699c1970dda078c8708cb51a330c241c84d15874201a425e800300ba1bdc38e871f0fe61f8c3c3877b082e0f3c21383e10b66094c00f802d006a343c07085831a2a14741e44d01a2a215842b2869b0dda1a9467b8cef19cf15e41c8830909dd226e37586670cfa19ec1f68d3a8eef03646874199879600fc0228083000601746318c1308ca0f9c68c807f0ef61f8c38f80bb03c6066444d8cba833300fc1e58c6318261194041800307ce346402e804500fe1dec3f1871f017606640d081e30eee1fc438981970dee1bac37684071a02339c048803b0136103c0ed89ce80ff000c2b0807f07360e846368d258dd641f268cc2af0566346c66d8ce5011a0384852407f88ca000c2b284bd0ac201741e783eb0b7601fa68bc2fd0c362b8a687c069018d34061e586a30d361bac3768c630bde32ec6628cb10c360be2673ccb322b6310a66fcc5322b633da631c6a30d361bac631403f80e200fa641c57907d60f8468b403f808a000c01f8c738ac2102604786eb084a0e9401484210dea091c06380d9200d) (ReplayFast.packedGroup 6 0x9d4631806b07960aec2b0840b0ac90aee38186a70d360c6c37b86f500fe03740638089089e0aec682819b1a0e15b462542bb8dd61bb41a5886911162254443861d081e0bf4671407f8d4e1a6c18d80030dda308c60d8c2721fe01fa13ac7030d4e1a6c18d80030dee1bd43758c2519de33d466d8c7f00ca037417e80c7011221f443a8247889e103c43740138026091c13d827500ce1f5a13dd17718b909d600186a30d361bac3768c23184e30b461b834b0c362cdc87f90c30bde0be461542478e06019c00186f70dea091c62e8ca1183a328c64980dd18c6031c861808906ee15fc654844f081e15ac452424780261bac631866b218617341238ce904b3098c6a342478e061bdc861857f0796019c00186ed048e43fc0cd853d01ba0d2c6948cbb0872031a123c7030dee430c2bf80670006320c1a58c271a0e32d406e856b11aa031a0dccd2901aa32ea0d4cd0701aa32d20bec003183e0354617401399ea06a467f846119b601840018c251932034c83d8cb3002602ec0668c49008e03740338078802733fc2308cdb00c21c7c3f1877b0026430c2b28cf3097a0e8413283ce80271c843e787b50e3a1fcc39c8cff08c2000c61280dd19b633ec29e8b31034e05f40098c6a83531c0c67b8003184a037464c8cf500ce1bdc6598715018e15fc67d853d05fd034e06982ad05563372069c34919dd00fe6838d0307ca3432001c42103520aec00186ed07220c2487084210006034c12386eb204a00fc12c40d3835200fc49d80030dda0aec8a8838d07220e4c178830904ea034c62683010116425c0dc81bb01c61c0c1a3861b000109d615d9151072a108437681a900060e3401f893b0dd60df464c827b04ea199c1bf82b910790e561ca842180060bea1cac1a90576000c37683910612454401f8ca106fa41ec63b816d000606a4376839105e20e341c9803f00ba1c0c6498ca308aa02ec38d871f0fe21f8c3a2872f0426050c2b3856b22710e0683c831722c10c06068803f19250aee0d4803f00061a9c34d86ed07220c5c83c8261192d09e615d8c9084b344d465141a98352000c37b86f50dd609648a882fb06020df4234808f0842109413c8d0e84b300fc00186eb0dda0e0412c808f204a109464f8033037109660d4800305f609621c0c03f00061bac1c0808f084a00cc1d2906b07290e060d4800307ce0bec34d86a3079617bc01f8003194632b464b837d01c216ec04688f3018d0bee37b86ed05f50df601f9178868f31fc8788cb2860300fc49d8003194632b4123910084b300fc49d8cad192e096488042bb8c3631fa132ccff0b76336a0d4c03f00061bdc37683470e0600fc00186f70dda0c040d48703007e0ddc1f382650dd6199c01f800300d20de4687903b193e0aec0da42658dd6199c33d81a9007e000c353869b18c601ac81d80eb063641e413243778dee1bd40458089011e30f4227856d19410d261588cda835300fc00186f70dda06a41a3c2fb193506a6381803f00061bdc37681a90603328c17dc08b212e06e401280ef0602031a0d4c03f00061bdc37683e703520de41a38c9e83531bac333867b007e06a40458265992e099465541a98dd61c0c0698c63204a01ac1f3866705f60ab4042803f0006017465b81f519d602ec38d87f10f2606a433d866d0e06034c32a803f1276103c80583ff1a8e15ac66140d381a2034c65e42fb807e000c37b86ed05f6454464c83478116425c0dc80ef1a1e0c0606c81de85f7000c3758c630cce01ac621888e83eb07c40fa8c8d20f232a20b9ccf5229a33420b7ccdd18261a8c34d86eb0bde340c2dd8be080e342bc3bc403f80e200fa075c17316c501fe1a582fd15bd00fe01f800300fe01a48a8816f05f60d2460880eb22ba0ddc609846106020d1a1bbd15d007e000c376855906961f44445819c86930bec1e5845d08c60d1c12387030e490d1e69a8c731a510bee22b845b08aa33ac62f856106f2102468e416f80fe000c63a816f00fe4544034803f0106065c001805d0dee1bac37682fb068e0e341c8839305e20c24075800106ee0abc05d871f0fc61cbc1a480e1048e031c04488d903b6186c4168cbb037e31421bbc00319ee32cc63f80e102ce03a40639137011206fc624434980ba197c65e434785f605bc03f915100d200fc00180eb069231a41a343499a0e304c070824718290d1e67b830181c2196a17dc16f00fe454401f808300061bb41e582fb06e60e4417883090692000418080e9068e0e042b28d01097a0abc87343498dd6199c381867b04da34ea1a3c3cb0d361a942a984f318c10c0617d807f00061bb41c8830902de454401f808300ba322463f8247055e321c05d8c8b217e1c7217dc16f00fe454401f80830006017444d861301761c7438f87f30fc61e1c3bd834706020bec2b08409181a31b41d08c8b0c290c06041805d00fe45440b7889b0c260c021a3ccef1a0e304c1238c8b1a090c0605d803f0dda319439087cf0f6a05bc03f9151007e000c37186eb0dda0ddc67b8c0f0ab6091c59d8be7098a130467a8349068e185c30887de82df01fc0018c7508d201fc8a8808300061bdc376816f07220bc418483e7060214ec000837d0aca158425e90ba86fb020c02e8cfb06fa0abc855430187ce05bc03f80030dda0e4418482f1071a0e4c1b9846922a200fc37b86eb0aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae0268ff080df1bac3768b1f164214f4022c61b1a91005e39080ba80271bac37680130186078400b8c9b1942325c04380610562011413d8cad229a456c147829308c2325461e8295003e010c0378039019a324a037c003183a10ac7f98ca2808b41c41318c96802f004c06180030dd61bb40228c27002e01bc6774017808a03ac609801319ba34140018c27002e0f2c06080c50d4e1a6c30d8163063632040b990c721361bdc3758c4b03b606fc0d1c2f7138d066e6838d050dee1bd43758c4b089e076c2158199837e277a0b9cc810dd6066c17b8b0682c703040ff807e81d701148848d0d04c63372037c2470525011602286f7226632ec037834b19ea456c62881db037e068c4e4406f8dda068c5724045808a346c00980c30dee1a9c34d86eb0dda03ac18d806f229a456c14981db048e020c00186eb1846306c61b8c1f1842305c03082fd08c2010c0df80cd138e435c20789c280df1a9c34d80eb06360114037816302df011c80041638d4e1a6c18d86f70dd61bb40ed8163069605bc30d900307322c820b7c6ed19da331462c8c9105fa06fc4df416399b6312463f8cb305fa06fc4e440eb808a005c1e580130182030c37586ed03fe03ac850816f003e011c149816282df0304062807882c7058c1a58c690dd61bb429e82031982315430d81bf139d058e6248cb313f633ea075c0030dee43fc6198c1f18d230948ad81db13f6305a022c0170106004c0f086eb0e06442433585b3008a338c6978061056203ac64380e905fa058c1a5821b049a1d4c3a787b70fc632ec399873f0eda04fc0d282050ef9058e12f817281d734a406283f107f6344c69583a309b60f4a022c0130dd6199c884870301861bdc353869b0dea1bb40b7831b02c645348ad828f089e0ae40ed804505760bf4647825f18f501160758045033e27220b1c6a70d3605bc18d80130e06020c06080c50006034c0b18199069607d484d8c2283eb0bcc10d80610dd619ac2d9870303c21bdc37a86ed008a2b8c56f824d089210443a980530f6e1c8c05d900102f9066606080c50006426c61241638dee1bd4376844f03b606641a5804503ea0bf46728cb102c6311a0fac6ed18f232240b18c3a833333dc6598cdb189231fc21581bf05fa27020b7c01303fe44cc0cc816f19d1066629e839901d505be0ff910904b1058e0df842b139901de37b857f00061bb487f8c33185e307c2b58b34808b1bac3768ae315be103c56e40178106004c0f090cb18c61c9468d80771a0a33746098d031a960e842dd8163190203a40b7861b19de01148a68ccb0086005c37f87f30e3a1de405d90c9019a454a0b7c16319021a9c34d831b19ba318c6098d030b761a8c2f786eb1625058e66e8c631826340c2dd869b0d4617bc37b813b19ae32d429e816f0c3633bc022915b037e076c4fa407780ee318c69890df0d361a8c2f786f70f122f8c1a5819f19ea280c8ad81da80ef004c631869b0d4617bc86580830182031406186f70d4e1bac3768163063607d41328271229a456c147829303b60a5410b827904fa338463e8cb10332331c1d080e9037e010c066801700ee026213ec00305fa1c2c60d4279800609e43858c2284f31c2c0018c2b182e307c2dd81bf13890996385806e83eb000c3858c3682c7004c63180c1018a07fc38581f480df000c612834b04c9004e00186eb0dda004c0468293003e009c0378fff183901be37680130dd602341498027003e000c0378fff184d01be04181630dda004c375808d0526009c147829522b645340f68c5b00de091e06e809c80df000c6168003186e1184611806100dd07d634d86a30bde000c6118c37185643fc673416380261bb4375808d0526009c6218666813b009c049c01f00f101de30c871680df000c6118c2f1842305c15880430856033c01cd0d50139004e351869b0dd61bb4009803904f607b40f58c671a0a33746778c131902430c30d85ef1a0605bc2dd81a1168100e60378c9b03e207d401c8c7680df07b40f58c67190200e68618c62802741ec00186a70d36004c18d824704f6058c03b8039184e341466e8c131902037430d82f700dd01fe0018c27079601ac375819b00f2012402390d121ee27da037c003184e01ac37586ed15c62c1c0cf89c721a201e201cc6a70d360c6c376834b0072338c4498c8680731a9c34d831b01a60d2c13280dd00720bcc15d403986961bac376886710d22b7c57184110a7a09e430d841301d233b46a4821b0aca12f403781450e621cbc3e787e30e0e1d7439d801704fa069401c8093052a06ec0558c5880ef058c12386a70d36004c18d86a30dd617bc03b8d0519ba340c6098c810b76186c58940778d36091c35185ef02c609ec353801306361bb41a5807719c6321c69890df05fa2b8203bc163048e09ec1a586a70d36004c18d807f04ca0374032869b0dda1a942b0856509de149403b8049008e43443a542bb85ea31f2132c0030dd61bb46118c1b1a2e30da03fc71100fd058e123827b0d4e1a6c009831b01a6000c6128cef19ea336c63f8cff00ca037417e846104ca0f2c0b18565097a01bc13accb3019a426c624416382c62c32132c6a30d3633cc2f782651629091e353869b00260c6c00186f70dea1c0c13a8c5d1936328460e8c9718ee328c03280dd05fa031c044824706ed09d638180130dee) (ReplayFast.packedGroup 6 0x3304674804518aa0bdc38181bf089e2702009c0031836308c17b80128003001437b86a70d361bac848831701a60374000808d229a456c03f81db003e066c03a803921ee061c36e8a090d4e0ba405d840f13660cdc4f140bb936e0cdc4fc400181a6001434d86a7062e424405d80010dee076c06e86eb033644aa05dc0052122037484d4001800a1a6c353831703fa424437b86a30dea076c05d90c318c617bc000827b0c36336c6598c4919e606fc2dd883113ea316c207844f13b902ee37b800503b6034c06e869b0d4e0c5c84886f50176324c654827b187a1c0c2278ca30afe15ac21581b513b502ee37b800503b6034c06e86ed0d361a9c18b81fd071a42440d480bb0372330205dc6f703b6037405d81b98a7a20b40dac19b21ed02ee3758cfb008a02ec62a41a9800a034c06e869b0d4e0c5c0fe90a4834b1dcc3c5419b8092427a0b9ccdb04b642d466440d38006308c069914d04b63082069c0050dda1a6c353831703fa0e3484882f101a605cc044870082e7000c60f8c1d0dee1bd437581db182e06fc4198c5b185e113c21589de81a7000c6128c1d183e078c37b86eb0026186c0448c3703b6305c05dc667037e0ae4414882480ef000c60e8c1f21fe308460b80e9008606fc0668099034e1c4c3f887368027000c6118c250556186c0098c3680731bdc37a8ff3089d001601c915100d2001483c81970d4e1a6c37a8399062a06d488887d904a20aa403b801f01b201e203bc03922a2000c6168c2500ee186c61b4045808a33ea049c08b03f6316a03bc3790e0609cc03b407f8dd61bb41494039800a00e46828003184e05cc06e8065196a33740cb911920f21a9c34d831b01161bdc37586ed0d4a01d403f915b052600c483581b703f6077c68583990312342436e857d09da0bdc5738569161d01fe0018c2702e6019406e807502be021c65a81972232079466e907901261a9c34d831b2222034c677861b18261c0c68381a908aa02ec38f87e30e5e1d3c17b807f027d00e600290790d4e1a6c18d8039200205ce024808b0dee1bb4891416380964002049c05f00c231f203fc0610dd600443a8824c8073065c88890790116000c6118c2d183e306c03082b1010e079c17e8013186e118430d8c25221a45348ad82951842305c06680430072103c5864013810e018400186eb0dda1c0c617817d08aa02ec38f87e30e9e004c126821704360a4c61240138dd61d42002c0050026454413d8379193e1c0c1398ca307ca32aa037c14701fd00fe22a84611a790016009806900061a8c34d806f000a00fc6138093007e3414009915119de0014609861b0006309c06e8cb500d2426c0cd403f800a01bc009806900061a8c34d803f185a01fc049c20302e61a142f28253003e3fca03fc06f007e058c0018c2d01ba004c0028d3122a233d40f6861320f634a40dc845b0176024c03f416380be018c64381631a3901fe06e871d0e421fcc3e787590ede450c03f840c8127454467a8003185a01a410c90b319a100fe002806f002601a4351869b007e03740d281f504ca080c0b98685012509963ad9081198907d606e915100d209d20d2c01300de001401f8069034a080c06e81f504b31a140b9420381ba1bdc37a807900360084023804d033a0f4c228855d08fd07d603486a30d36024e2f2809304a50696009915120f6001401f80dd03da184c03486f5034a0d2c0b9868703ea080c03c85d500420f52101c6eb0dda1c9405d80631122186c69341f586960374034871d0e421fcc3e787590ede01fc15f82950502450c10c80790096186c66c407f81ba07b4034839300fd06968a880690dea33dc0d28cf302e61a1c12385d504a5069606e915100d20f6c12c417381ba0e64162403fa2a2000c61b875b1849001600986eb0e060de4333867b007e004c37586670cf60de438180051a5234741f28d2e800b004c375806f0cce19ec1bc87030caa454483d807701ba0e6415f826506960694002817304fa32f20b9c70301ba01a484d8202800b0d2c156829503ea07b405d871d0fe61ce43ac82812286004400282190356103c01c827902e609f665c83e5198509e666982a318a506961bc86ed00be018c4018c8503fe343a0b9c34b055a07d40f6866d02e602ec38d871d0fe21fcc3c987390eb20a048a18011035606942078209201509968a8826519ed09665288cf0840703540668c5283eb117422a8d1e82e70ab406e81ed00d202ec39087cf0ede01fe3be82f10126094203bc003185e30ac1f28c3480df004c8a8907b00d2000c3758c6700de309c6828cef196a342c06e845f0a7a01dc60986130c36235c03f8d0319161e1c3f9871d0176033484d8c4a80ef342c65a8703189e341a037c01322a21bb40378cbb19ea0d2c1cc8397164501be009915100ee0e640b98cc119f60d2c1cb806e82e714f46348cb3072e2d8a03bcc670026454483d869b0dda1c0c03b80dd06f205cc0fa820307320afc16282950cf61b6c13c825901aa32cc660834b0a7a2ce419e8b1e84f31bb465e8d3519ee14f41a58397163d096605d871d0fe61d6439c82591a8e0f9469142598a7a0964132ccf307ca33f212cc34b228600440d54203855a311467d8cf70a7a313a0fac45d18e105ce37b857f0dda018c6798d231a3e32e41a5856b111901de0018c25069601da0b1c1ff2185)) (q (ReplayFast.packedGroup 6 0xb541aa48298a9e20a24e6c4810afd26fe4df8398938f442c0ec49c595160db451749c38a5e1b82447c545111d26fe3998582936713dc82b493b85ea3b2246cc48709ee127246bc5490af9235635082ea918f151437d48a58a8a12ca3e5c6c90f9504e607781b0826704e400e8132914703bc0d9489b8d5216a2449c3ab06fd224632886fa911f160c2be87330731223620986d50ce9222e06d80ae910f014c21e887d874a0f223e4c60b0f9121d630586e090df1aac2d748698c2a108a433c6c70db920f6167835a90671e6424d4831847a0bb2414c0a903bd20961e084b89007053c400c6cf09e51ffe36783148ffb16ac35186fa8ff3104c2b686208fef1aa42d585a900b20e9c1e447f3891a12d23f8c3c10b5d1fae367814f06291f8e37686fa8fc316241bb46118c22108a3edc7bd0add1f66367814f0a4213b23ebc58d006d1f463cd849c8f0f16343c347cf8a8e01da3e6c6490df51f2e30586da8f9316242d547c7a24a1b5a3e2c2cf06a91f0e1db85a88f7312242a147b7810e11841cf47b5803a090a2dfc54f2072031c04481da882316fc2ad84108133083439180988f67014c05647a7a0ea41f41d290068f3f017c2638699203e05123cac58f06ed1e4e2a481de8f2307dc07a81b0841f0264391820e8f1f03ec16781b08f1703743c4c04d09e11e1e2c580368f0b05540ae84d703291c1632187048f07037403e459782be01f203cc59700f11df63be845908c63e723becfb908ae3e7a3bdc03301e203cc01c85d78bae177435747798a9a1bea1d7c54f015d0eb61d783ad0d5d101604282ad08091dd62a384488ee70ea41e44771826a1dbe2a681da8edb12342594769859a0ba23b3c54f01751d8e22d8e708ebb11641cf475b80ce07f4063475983fe05523a9c64507011d4600d84f08e9f16242d4474b8cf60b0a3a3c6830df51d0e34284828e7f075437d47398a961bea39bc385018d1cce1008c5a8e6304c409c80f105d11cbe33486670e57163c1c047298c961bea392c0ed02b91c8e86e87468e3700740b0434d8e360d3238bc3a3202918b618683050d5d042e04c810b0c5a1c5a390c64107011c7e17b840a8e3b152c25a467f8cfe1bea38dc7690fe91c561d184d320291c461d183c88e17131c0a24707873e4262382c58907011c060fe86ff81da0552221c0db088602ba1d4c3a9074e1aba37ec4230c3215ba309c61308451bce24483b909350c660b3840a86230c4435083188dc701ac80d419d80d6067234cc45f21910fa62f883e88cbf01ac62d4003800643fa32dc3fd204518ce0018ff68c431b94310461f8dca187a29fc6e70a7d09fe042827e834f020c0d341ab810606aa04cc0810131105e0438416879f018c1e7424d80c209320a2c05f0289050602f81408287017c0a1413f80be04fa20ac0870829106604384188137020404d42e58d6a0b9224fc6b3093d128635984a0893b1acc24e4283810a0a0a20dc08708350d36374834c8a871b9c2a145418dce150224dc6b30935066e033819a8c631fac3d344218ff21082317c7e30ecd18b63f18728873f1fc41cf462b8fe21e1230ec7750ec518663e287c28c2f1f143d946158f8a1e7a309c7c50f2118463e287428adb1f6c3e6455b8fb61f222acc7db0f1d14ee3ed8782898b20043e544c190021f1a21cc7730f7110963b9879488471ffc37944218fee1bca209c7fd0de510463f08698881b0d2c0f682ad06f5102e074805f0df90f662a6904a87af1b9c8a043d58d8e418a059c089016502be04480ae84a301a412843d3811e108a1e5c6eb0c590956034825484a701a4129425780d2095a149c08d05250a2e046828a851b02341464395811a3f82148c08d05210d5e376835687031bac318437f80d60f520aac06702a9056e033815a82bb019c0ae407d80ca01f2056c089015902ae04480aa81630224058415980ce05620abc06702ad0df6375862e86f31bac31943778dd618aa1aec6ed06b90d66376835886ab1bb41aa434981162eb20d9c08b036506c604581b0836f022c0db434780d60f5a000c407000101fe046807e8603115c67542ff8006431217cc3ab20290aee0018c36851f000c6194281800630c213ec003185d09e60018c2c84eb000c6154265800630a210dc0031849085e0018c228407000c61041f58006307a0dcc003183506d60018c188353000c60b41a3800630720b9c0031869034e0018c0a8177193c37d40798b2a00da03bc6450df501d6023806514910116012803307a900e603583d880271edc3b84001800a1a9c34d8381000a0004833906d0dda0e440099085018601fc00f808703c207f4100914d22b60a5403c800300ee306a009c001002600e403a80050dda0e440fe86eb160e01140018c1b05ee308a03ac01318ba00143768001072207f410080030dee1a6c37590ff0c3a14f46608ce902d20bdc4a38ae3033e271c0ec811d031229f436e8337162d00e60098c5d00021bdc37581db17ce00143768391040207f4375861d0a7a33a403a81a28027001400086ed0722030c0f081fd002600e4022c04720da419c03c40398072325c13d826320e100e600086f7000a076c01c86ed0722030c0f081fd00260e2c83386eb02e6186c38286670572011203accc1037e3152022cc8304ee296a01cc0050dda0e4410081fd0dee1bd4207861d0a7a) (q (ReplayFast.packedGroup 6 0x71c0de8d50897f01ac03380651b1e0f946c24217842e321425f86090a5a205c305881b097d182625f860910371b6c40d8c94916f19242d446098c16181c4658101042e321425f88170a4e182446288b708e222ea462cc8509ea12fc46684711189182664284bf0c16085c40b852707e6182246cc48720b5231646288e1090e416c81e849e919b238c47688cd090e416c81e88d89197019c032818b042e12fc305881690ff096c6e14609897e0314035806507b6158c7004217990a0314035806900ce324c36c8217062e1ab430488798ac213ca43bc06b10ee0f9c1f98e9890ef01ac032886d9ade0f6c6b6474380ce019463f460982be18242998c848c13321425f80c50a3e158c644806700ca0f9c1ed8d8d1bee05942578d74842f321425f806b00ce085c30483e707e605dc0b68e7b095e3b4a304c06900ce019464b8c85042e147c64984bf00d601943a1846b08e2232c43b887f10da1824325854b10f20f3413a86fa90ef04f443b48cb919a18244654877990a147c062806700ca158c6c64743865221da10bcc93097e1d0c649815f097e01a403380650052009400c821719360fcc0bb816d1cf23b0c09883c90b423fa264dc06900ca019c64bcd7f02d2368a64ac06b00ca32447d883ff1c01324e25f80650db6206c6448c9187ce0f9470d4c8980d6019c0328e0102da3b7240fc6c70db5205e40b8471103d321664484bf00d601946428e1507ce3eb2647c487093532363648c6c991312fc6428c8900d6019413083e31c011d0e303860b0e8611c443f824b11d9322e3638c86991301ac034806507c60ff46e64c8780d6019c24684ee919721cc12588ca9037031436385628e8721dc12588e0897f206c035806900ce019464284eb0e8638546c68dd51c020bdc25f905910e51d0e40d8c850dc202fc03482610e863da2642c0c510ce158a641c1711af5206e479881a98ff31a463f8175190305a46b24c7f80ce31a40328c7d9af605946b44c6982f605dc0b68e76828b0934845814491e703142b0481b98d20194147881b017e23cc23f873918f702fc241864b08fd23ce033806511e531a640d815f0a661b1c36d80bf18d231aa63ccc791f6216dc7d94c798b7216ec7e748f39dc605b4707481b9036149c411481b91e6206c06285630c1616cc05f806b00d2120c3348f691f4e16ec7e3481b91e631e4303881a98f323cc06280bf00d2019429385630c16120c70782611ed131a6305848291e7208c293852d09ea31dc82088f318d221e2479c0c50a4e158c63c86db0d8a23cc1e688d098f301ac03480671dba0bdc7af4c778d921b6a413c29b057d2016413880498eb194411e8c7390de0ba2638cc7106520c7c4044c71901a0cd44264c6d80d2019c166831698d7019c0328c6b1b1205a46d54c6b82f605b475b4c6990ee21cc3d1887098cf01ac03487bb8b0e17aa3d1c48720b615bc3d187ba98cb013403d4c618b1e0de262fc5d50e19317621e8c59874a107a62ac1e7072e428a629d06104a106ae29e81aa98a30ecc357485381e2007c168812e90570f1c02a85ae88ef11dc2bf481383b61e4c07790688f6315b43d8418d80ce01940c64805900a204c0848808904f214c41381071055214e082810310a5313e03381570056031a48ec06904a600b40634907923a025c4834c4d8d721b5a625c63f086131262468c478d9e1aba622c5490afd310e1b88c4290fb16ac2d4805910f9310e31f8097086b104c2ac8434987b1b3c2744c3b85a604641764c378cae161430f4c3580a602ca395c08f011a1caa619c089011a194411e82a8986314b436e47df8d5a0ba227ec10509f902ee2a580ba8d831b042c287de88231b041258410985f30bc72184291c7d30be215842d1dad23a6474855511bd30b60168250985711bc37e4c2995c615c2613c52310cd305e2a38c16984b103c7ea48a98c7e22a2611c38106f219043344c21811e02343824c1f8d560ba260bc64b182d210e047808d0c6e1c144214c1d8a8a14743f94c1b9d1206fc7134c198d620d3260bc08f011211d42274b398186023c1c880049153023c046863911511e86244849c89fb121c27e849c8c3b18743d04771811200ac00d808b0ee2075a435cc1310d600ac061815502ba2ce460b45c58b8a1aba59cd0551671305e01580c302aa057482a8882982b02f4162434d8dd20d8c1a6486b982621aa454c705115121ae195833d10d5304e0618c1187220e62607c16305dd3036241844e98171be40ed4be18112022c2a481da975b220c44f8b41863a218259cc325113d2cde387849c966b02f424147d18fa21fea598c86909352c860e18e5a963f08941294b1780a602ba589c14f091a12cc7fa84ee869b18e413b834c845708ac11686ae961f0e9c24683c8960f03a45704ae79df610b477c4ae582420bba3dbc0d9053a02ba3b1c1f906a606c23abc28d058619041bb4713853618ae10f828a882f019c20b4455a13a031c045835a883310ac2148e2e882f01ac2754283850639cc2308e6e850711543b141a180aa04d200ac5e104a90026230861b055e033c215809b0e261d5c31584170832002400a87b703420a0a571c61908452b8602f906e95bf016401b4a7d8b22294636686ae813b02741294a4983ee03d40ae49fb89a60d1a4fbc1e52156050a153c2a713eb036405749dd8706) (ReplayFast.packedGroup 6 0x40542f550038a9a400a196cb1b18122f5c1969049133542861918b0ca0e314b4838509f8dce2f9a84dc6e71a7942663459074a11f300c31e8a669dbb301431e8a6897231b3476e4a65a11e2e4431f8a64a12f0e0c1cc5091874a0f4a847c63b0c7a2902310c48d0c41132626486310f5d1a2e327868aa1171af458c50878d721f1a840c04f015541ee7ca8fa707c2383a838c11f0975408e3769022a0df2c442aa8b0294630db451846218a3e1882836c54d0fc541ae1b689a8a0c70d9c1b68a34a0af013c825c0d9015540fe0e784b8a07b0a341ad4cef99de2a72811c2d518911f1e35887c6911f14ac447501f8c92161c30285a8a0371ae45c750038c921f8a7ffc6cb0d5d0ece32483b29d33192474c4ff78dda0b5436486ae9a3f347c1464f8f8c923e3a7f8c64b0d153f862a48fe09fc7121c5e24fe183660d6a050c54f0141348e57c8d23171d347e2c68d1e8e1f2f9c6038b9517fa1224287870f18993f3e54e833f128134f62448b308f1b34f43c6843094430c8c5104fc78646287a7d9c47520e93ebe36386ae9f3f04144a04f8f87a60ae41d94f7d8df214bc2be4e738f3639cc2504f7b85aa27741c186c919ca0c4a7b4c01f04a13d7e36483128faf16c42d583c50fad3c6610585749df31aac8154ef18a4e1b1c36f4eed8c16207a598c6b316613b764ee838319ca341a764c05101653b0e35086da98a30ec46284e998c161a1a73dc6051cb217a463f87e49cf30c8c50e43b3806a00841d94e778c7218dc5084e7389ea1b82667c2d507060d5a1d9c3b3074a333a738c3c90b5d39be19b8b649cb7200461e814f0a7139662c386050b5521a643484a09ca30eac1e94e4f8d9617ba721c6bb17a938fe08b80369c0f25041968a808fb71eb43ed4ddd865e2dba6bac34112811a3656b8ac9159a18d432b8c370d1a359a6b9c4750afd35be19c833312c135b61998b629ad32dcc198899c9acf11c4300866e8ff300a483e4697892600da346c4c50fa51a2e2a787e28c431b1c27445438d2e1a2c34686210f62150a34bc7f50ff21eac34b4d658d361bea6a5c43b0df53526149822d043e16aa2f9c5f31899351e18a8d4583ee03d40d94d3d8f360b8424e4d318c0e161c69841cd8c220732384c6070e1134ee30390409a6b142c24e4d3381c20b12698c6c50bc92bae197831f15d534be0848107123134b601b82dd0cb7125435743e987d2196a695c4890f7240fc24d4d2797d630046938bd89a5303b418b4d27879a15547d64cf999f2064a691c2c90d81348632b8bb48b7b0f342de4d1f843e16ba68ec6d71a371aec55e4d1988e2301268bc3c51a2b08fc2d74a838d621acc55949f780be27da3fcc6e50ff126c627a86de86bf0d7c54183651361344e27f8b9e9a23089414949cb86c20dbc1b389ca86bf0dac1af89ae99df0c9c5404ca98dca2b4a409c5491025083e066820e8f0b07fc3c2440583da101240dcc9710352c4e2908b128f3f07cc3cf446988d233ba0e5c365039523b61f688ec9947328c65441ab83de06aa686c0e122dd1a660318698998307ec2b048f3983a23ca650c041198123162a788c4993307f468c4c378c6a30da3e4c6490f91130e0418087194202142618c989a171bb40db80330dd6425483e81f900091f8632187e099bf172466f4c8b8a3e322a421c63f10852ce63768b389a133df47bd83e11bb91a5e34b85429a0f0b541894d058faa19c2681c21d04a9340635585ea99ff162432185aa99fb1ab418b4cfb859e0d5a67cc15b0e4a065267bc2010ac133d602a8136998b0dbc1b88a18964333145908ef099e731a46c581651ae505e635f86bb180105c6634817102f23592678c0e10b0133be1f38cc298ff1b342c385e487d331fc1f44ced81ba0b1264fc35b053640aa32dcc7f1c22196c70b4c7f993e31fa675c4df0ac90a5e2c98036816b252c4a083231339026605b80b5037e0a5c021809899d30d6c1c84ce78b9a0dfa672c2250519338e3228595083a0dda670c1fd071d337e34e86a30d523376830825299b7014c05543af817e00641d780aa99b3153c0ef4cb380ce32cc1f083e71dad335e2a584b899a70f6c7074ae38912126a419c7e7091220ca2bacae30ae933462bd86fa999f090c2d74ccb819a0262664d01f079d331e24b86ae998b071c0de8e5091e7019c03588f309d532de29b854d196d330e66183f307f23ea2661cf8907fe3e3a660c1c7019a026a65fc6cf063532f62a687f2993700a400c8545193532ee2d48cb98d5212e265bc48d097132d66d38dab07b636a2659c06700ca360c658c3db1b1123b61f288ec995f009400c81370a5604ba384c5870b51127e3cc849e88e71c242394cad80d6019c354869d09e532ae35686a109e51c3e1dc870f093532a66548f8b08023e3a654c3f707f23eba651c3e107da0fac7cc4c9f87d60f9c1f68fc296271b3c5894c9b8a8e0f2264bc06900ca00a464acd251927000413c4c899c0e10b46af4c859e320f9c78d4c7f98fe0ff41ff8fae98ff3e942008fa891db0f7c6f948e38b0e16aa470c6a90d3a13ba2f6c60d0b0e16ba2f4c5ed0d3a17a2466c1e51dd1232e4658eed03863962465c1c7037a393a412c48d0a962092462c6530152114a45dc1eb160d206e06280251fd206ca40bc137031518263048d691a9a06fc6b346098c12354c0e18d928c13)))) (q (q (ReplayFast.packedGroup 6 0x16762ff859c8fd3216442b88488b3b024428483c120062b641df83d30fd241242a686ed0df616748118e068fd32b6423e855f15921a3454f8a3108e215bc3df87e90bfa347254fc51509fe2aea549ca1106d22a32509ca1306d22a4a3edc5fd0bea2b2a284c5090bff0b3c09582ea8aeb145c27f89348a1317fc28480910a9a429437687cd0d162b2434687db0aea11f454f84b902522b5c2388f9507f201ec7074a9f8d1a123c1e9860114632a9c5608acf081e2e022ffc0910a9a142485286ed0f9a1a2c564868d0aea11f42ff8ad708e23f12346cac50aaa2af22ffc60715a62b14555840f0d191426048854d0a12123482484b902562b64703848d05aa1b3c811856d0bfe022c81e45ff8a9a123425c81291c7e03142b08cac8a332a741b48a1a8a1315345c8811f0bfe2e4408f854d146202445c8811f02561a2c56c85090a3217c454f45ff8d5a28c228cc6a90bfe16b40cb902a8a13146449b850915712a7e56c8ac91a3a1f9c3d68ad3158a2aac6128abc8bff2e442428091200604ac08f868b15922b6428c8a9f1a3a17fc1a0893c953f2a7c56445198a32140449a4be594da2b625c8c54d097614dc2a684b90d5a1aa424284bb09ea1a2c04883d9032e1f8c82281df15922e442d68051054d2e4656c85f1153e3472552c0d905852a7e3f387ad15a62b141eb8bcb153d29b619e8a9c946314dc25949978c7e2a92496c35706b2023416e48df811602341ac48b181b22c5a424c2dd006e06bc81e46218a3614144bd42dd85b60b7401b41dd811602240ee46138b1a08ba2f9c335063e250a281c4711fad132e37386e517c90d9e1978aec864341f4228427186ce28c2048d0990122132c21985750d6a42bc138832114de2fac60383b706da1b9c30985028aeb157c2a690a5078e0efc2af848d0aa6153480982170a3e12d408b856d006e030c2b0456d8dda0b6c2c686ae89970f0481b903f1ff5024684c8091065a10cc1e0903e886710cc31b8639148d10ce534863f17290cb676e86390c6a29b2048d0af0d6a1534376827106420edc1e083bf078e0cb446f8be714b62e145f588dd0c421b941b687cd08d62f1c23e843509fe02440ef81db022e047c25484af035a00dc4c381570b1a3b847fb813d16190cb635a832d0866132c1b6884914de212c31084ff14a9132e37383c1076e104c2ac850309fe15b2219c8fd11f6301c31084ff17a90cb61e086b508660db44248a6914de291c425840f0c4211ac19644338dce0f041db84130846156430c84330996140c2b6c5f3078222c4457862116fd140e5cd8a6f081e11ac62544cb899630a2219c3c111fa23ec6038b950c4211ac219432184e21534376868b0ada2e145f590a50f9a2f1c5f4846f0fb6261c2818be70dca1ad452d836d0aea082c5b18f7b06422c323edc54d20e115b635a854d0ada13d425984bb091a047c3ed899706da2954281892c932f13d4259848d090a265c28b8980932f15542818fe712d91f6e5ea8503132d15b62a690030ada0db45348a6f14da291c852846f081e0cb61968a548adb400c37386b50a9a104c211856d0c321f6c6b784cb1ada103c5c890a517ae30dc69d8bd0972330245ec8c37209230044ce8b9106422c72265c6e70fea1eac3fd86310a9a15547ea848b07ae103c0cb8ccf03b22be408f84cb12d935be37386b5082615b42a68c291ada103c6b790a517ae11bc61b888d17a242862f890409adf30245b98bd908de41242ba820b133935b65cd90a516fd30a637387f50f5615342aa8fd507ae30a4207819716a20764105811f12d91f6e6038c05172a4294237843397aa15542b74271a13242fc13883c10a2a400c23e843306da29b452d8a4708de103c7db84af05c23a92219c3c10dca1ad42198b8517d211ac2fe888c88671ad437284130ab20f041db8433218e17cc864443387820edc2a686ed08661bec3ed859d16a22dfc811832715f11f6e37286b5082615642f9c40f08d610c2219c48b218909c685f90c320061a2c138836d14da296c523846f081e0cb452a9049067224b2196c5550fb63f52138d0c30dca1ad43fd87e904e22fa42f98be31ada2e4485042718dca35bc86390c9081e09c435a84130ab21b4c16f854d065a11bc219809103be047c05ac339016943265bf9049067225b2863c6e50d6a1fd43d5855507ae122c7f381970646333c57c4d6f8a9a35bc25c8485091a43141998b5ea18b1ad42aa83331fce2d42861c54d09ea140428c84b30976123408f8980a1830d9c1b68a369adf047c6b750bf97ce427c35a8a6906da108c30c87fb0fd21a2c5ca9003180a11bc28a85f30ade17f45fe85550dae161c5ea90232115299653286370c7218d452150b980be42e278cc5171e3142f623585150add423e84786390c6a29aa85dd0bb0c6e18e452250bb94ce18fc5c9500d8c0e4032859c6070dbd2e062358fb8969b047c0ef4a5794ae18fc5c04a33946618fc5a6503f8c921534376903708a219fc2d485b10d521aac81f902aa15f2fcc530863906da1b945ef86b50a9a1bb419b8bf90f9a2fdc3458b8b0826103c2b68c371a762fba855c3831a0d38fe2a686a90b1a162c71f84b88c430f1c1df854d0dda1234310851f0fe6045c77c86c7006e0b6c3574ef98b0e0dfa2a1c5a91df216c2138cccf13ba065c1388542a14b123428f84b2a147) (ReplayFast.packedGroup 6 0x28745218a3b147e122416485850cae104218ec0910d16182c30385f114ca3dec35a8b8708421f5418e84c508df11bc33a44c5977e142c5df83b921360c7c584431d972a2e64238866f0cae2e3a16dd0c11496150c51087d3170e292c13886b501220b6c53284210fea1f54262850316c2142453284890ce62dac18e8b148ce71ad43fa84c50d820b2433946c18fea1314360867396362c2c57c4671959e2b42281c09115e6065c2814509970a2fa45f1846f0cae19ca281cb8714ca10843ea850917d22f8c2818a5a8a132e1c53284230c2e10843ea8671160a2f2c5c78503148d0b6e5108a4b04e226c404882db065a022c5c386b50a120edc5198be917c611c42fa888c94671ad421087d51466142c84d4a33976a293c2818bbe936328843e98a4b0ab20cb416a87e90a120edc606864f170e1ad404889b1175223744248a32936319c44d8909a8a1330342a7864f0a1221242d449b18d9226c2338cbb5177e17d43384a338d9216a47fb83b7090a26c45984a219496156482086ed0ab21f342a787d301221f2c2198abf032e28845b1831d1619288635a8b870846185c51084891796348a510caff063a2d623e9ca4b04e215643e98543a082156216dc2db0a851f4e51086b5065a2e1c21087d5180a2ff42fa87d28a0717d42814a2181221bb43e6854f0f96297c519831d1441297e5c38bbb172a2f9c1dc850b1a79292e86085590c161a2c5328a5f0dca181c2f882710d6a10843ea8a4b15d6140c54f4b6196f62ea45da8bbf1617103c61b4a4b81221a2c52f85590c0e182c2f882710d6a2c2c0cb8a4a96171b9453284230c2e10843ea8671160a140c76e4b0597322f2c5f44a9f94c6195c6b346718dca10843ea8bb5177e195c3384a5f8ab2182c3458a650be209c435a8a5e94972b3c2ac809105aa1b24525903d0df2007c16a835b207a3fdc6728031006a0c5c54f814f092d297e5c384210faa1f4e5348d191fae3012138c55904e23dec18f8b10898313043e9427194be1ad42ac809104e21a2c51e8b6717162fcc53086e508422afc3ea8bf7160a0c745798b10960b17c42368fd695e72b3c16a8ad1a05640f471f85ac957f19243058ec31a392a86236888c9527195c5f742db818a0e3c16d4a77865e2d9a2a1c54f0c9e150c1e285ff1895297e0488bdb0d1628f45f98bb114be0db45304a5f832e1ad4211861717162f2c5ef4a4b9d4e0d6a509c5870b591ebe3248e588f1b19242d845598d161e344cb809110ba1ebc5098a4b15522acc5618ad109121562525c78d0d1602443d78a1310ba292c52f832b14ed297e4cb8a5f0863122465f843094bf0cac5384a4b8f1a2f1250ac0590485284e53c832b158d1e363d7868b0f19216e244840f0f3b142c218c3b908d610c22acc3b908d6103c218c49b086215643ce478d8122284c42d8a1506da29bc1b68fc70a1a0db43788489149629a41dc846b081e1e32525c36d1cf1285650a90bb14960c7c5854a4b9736288e28583b92135285650a83231443288431f86371445288657a8639143928561918b0d0a1a0c8c84d83b915f1216e0488a13147a216c1b68a2114bd216e5fc8b8710b61ad4211861506462bcc3798b0494272f041918afe8f731ee431f863714951ee65ba863914711ebe0488b6110ba1a2c5e28a83142a1ebc84b8a128f5f2a0c50a8a930f5e1ee40cb8ccf0a312a4e5418a150f362b8c84b83b9152528564cb8ca905aa1bb421184210c2a185c3f38aa1142a2b0a550c99709121ee484d849d032e0edc0808acf205616bc37c81d8942b2a841dc85f9166235bc55f49979cee265c50a47b98f722aac65fc40f15a52f160488ab496c31a2c19b8b608a8312242a04b61a12e02445e084cb21761ad416a9063084618545fc8f9519ca2d8481e801f006a0f2468f86f917d612240ec81011a692d8626584230c2e185416a819706a63b8c5c18b6108d60ee478c9031130a2f140a78cbe9f2b42ec35a84cb0846185c16a835b032e2fac771c7b91736103c6034edd948e296c5e5c48917953a9e68f828d1c7f007c01a83c897b71b9c3728bda9adf12145284d6d8d222cc268ecacf205616aa528c58714a12e1e372909e94bb2f7c656850f2135295e52b86370c7228ea51eca5d0c6e18e451e4a5d970e18fc52e4cad87722e2a424c58d0b162122625cacf0c9e16a42d583bd205a2122614c3bd0b5d30962888858981b153c3278021014a0f141904b9188e20db44464b818a2a2ec242dc3230a1a216a567c6ab0b1a40f2560c51516a90b6e1ab835905b60a3254fc13503b128c65ee8489175d217642e8ac70a162aca42ec5150a1e2aba42dc50f15f90d9e18f836682e305c46794859931a142c4bb4855980e18e453745ff8112023c05e8c0c8b3b17fc28585150b39214616e83548bff214428785fe90a32e742828bae8ff340542f447e9811600b481e45ff89f22f32284c0bf0a11167627f8ba28aeb1af435c8b148adb055c18845098ff2120c22440918bfe14241e086ed0a9a16743e6847d077e0f4c1e380910aea1234824851f19161b1c2b688490fd2217442d8851101621542388517081e3eda2bac50907821bb42a6859d0f9a11f41e383bf0122157c5648ad70d1a11c410b88570aea3f0425184af03ba3a9c42480310b1a3fdc0ac8ee302ca250242bc54d023e14b425a869f1861)) (q (ReplayFast.packedGroup 6 0x30160ea82ef16c9216661288590a2e2eba582c649160a153408f8b0b8df6001489f81d8960b192402980a902de0f2401a8253192628ec37d805301520f241d383a302de07545858195031614c426b8b0497bf30ec17682d1006d2b465f98b8b081e2f7a567cad1159d216e31b885a97cb014c0548be518ba1f825fec0f503152f96324867b0b561a8c2c587790791237647388dd0aaa23425edcbe5066e0cbc5b94bd58d9e125416c86ae979715347ec8037022e12d2419c8331703143c5c04af395e62cfa5e3cd2717f12e565ca8b5696a32d441dc8b58978b053c1884bbd823a0bba5b2cbbd16ca28ca5dec96116e60ce454e4b6586663f3a582c539100614c2560cac116ae142c5b24ac18a1e2b02419cbc10a162fe22fccb7316d62d645b188330bf125561ba8954930f261c19d8b051281261e5828a9c8a87142c2a14981930e15544c04aed8da21aba4afc057079204d416683a89293257c192833b1291257e576832912bd2e8e5cf832b15de0cfc4a54b9f96e60c9458e4b95865e2aca5b0c15310012c2e177832296131b2458440f181e203cc3574b0985b20c4a582c32f066a2582536c33714d92bce5948a69165d17de56685f715ad2bae07781da95a30cbc7374acf958e0cf454a4abf879a3e9a534c46b157d297603380c5071a0c4252bc09f03b50d9e35c8bd086470c8c1b343598d160d642c48647050e0f2c1c0841f14ba0e941d885af0b5208f452b8a690c160d9a55fc3b90a163e4a534c5890c8e0a1c1e583810d16107c1d883a50b52295c2d7823d14ba0d64334870906cd29761ac85890c8e0a1c1e58381083e0e941d885af0b5208f452b83228fd31fa45ac4a578dd60b5453e867b0cd10d661ac8a5d050e1624323838107960adc52b86a1011e02a42a78d17083a3fc415482dd0cd2319c2d2848308a50d6614385890c8e0e0415b808f083e00a439b8359035a031a52ec6470dd628ea52bc08f06b606b406380290d16107a525ca6914b9144652b851114952486287851b12412ae6287851b12e525be287851b12dd248e282851b12452a7e2878505173d2a4e2828b5294d3144427c897c94bf1b2c2f34a5d973e141c4b94a579746141c4bb4a4b89f225fa521d0290f89290676b8d8307ce3b4a3acc4ef0eb213a251fc6bb17ad28f637680911477152437d44418882160a51cc0c1071d28ce6b48ad894471a8436e4a21874600e223dc47b08a9287e35d87c68b7b195c2de4a158a5e1b724d8c48909162e8a4bdc54d096923ee36586af052f164414b48af8a0a2ae242ac3bb0971212619b8a1a864733bc191833315dd146686085188fd30ccc55a47dd86a60e621b3c36715b11f4e367905e8f871eac2a047b18a3e1b7a052c0a519b11e765498bf68e1f2fa41eb8bd68be70cbc2f9461f8f62187a378c035092d1ade2b084ec8ce30ee47c98f91085639b22acc1d903b6013c09a44c5942a16a2218c4931fd50c9e262856e84e30d044c74091864e2f9c338832704e2156416785030fd202443768bf3177623ec34588490c062e5438782db0aaa10c45ea4671864e09c4603432784e2156416783270ce20d0488b89868ce30c9c1388bea864f1a2c19345fd89261aba193c271064e17f4048867117162ec420783b90a1e34ac0cb8ccf06562c42338c433012209c42ac85fd059e19c442d8341222e25e2338c341222e25b22fec09117f22f0442a885b0d162e6a218c6cb1fda1aba193c68b01220c9c5d88327147a09c45fc8a6116ce0da452e4327812209c42ac8b8708620c9a284cbb30c0a2ef2218cb8708622f9c2448433172a14243ce853d05b510c621885f104e22e1c2fe8a57170a2fac5b18a5b077214541b48d6d0f8d17f621885f104e2156416785030fd22e1c37684330a16216c5a88b9b148e22bc1b488490f8e1adc35d86af1fda2dfa218c09104e215645c38431064f1ee45bd8bc1149e2d6423586b106d23c64193897920ba2bfa218c6b304e215645c3843114ae2e145f58b6314b611ac1b483271e322c3482e8986886302441388559059e140c33884310c92065c3f48b870866142c2848b51148e22bc1b488490f86426a218ca650d660b3c3388197170e1bc45c28beb16c6296c5f4846b0bfa10c2378ca650d6614245a88b9b1732291c2fe847108630da4446427184e20244218860b0d161bc455a8ac914ca1046562841115551bc637682cf05d20bac81585a303a21bea377c10120991b067f285408ce713e4288897a8a8713fc28b896e8a13122435984270772142c24d8d2b0c2a10cc207842316da0da45344503824e0904176443184e20244345831d15922aac4cb8ac5156a10462858430863b414c164c6db0dc21b1c299427185920db41388a6885b70ee4235850b209e2b8a138c2c905b6024416f827106da293c378885b06da296a164c2db01220b7c13882c90d162eec5f3843314450b2604882df0ab21a2c164831d170e024416f855905b60b2463b819708220c7c57f44118d6a18dc3fa87ab0ff62f2c3cd83b91ce640c40838bc720aa261a16dc09105be1564164868b172a410434582da863b3b0c33842db970e31dc21982db06da291a16dcb7b170a1ad42448d228593156416d82710c161a2c30385f11ef6024418e86ef06da104416444c58c321f72208ca6514d2293c42d831f143d0b2635a8a391482) (q (ReplayFast.packedGroup 6 0x2442c4854f0dee192444385390fba0b3c22a87050fc2198482881d10732333c1c28cf7057a19ec84e84170fee2bb222ac54f07320e1415e84550052107a22ac2cf08a9221e82987dd8122153c0ea803f039e455402a87dd03ad075601f864903aa1bec35185af10bb325c0ed81df0116307407790f900ae0014379c3a5006d0ece19b8d7483ab153c32482b91cb2075480c83b3170e31cc174876905de0e6460f85990d5a1a8409386850be239c41c883a3040207f42798949086605f452a85750dae1f1c3f383630f321bca281c3d30b160e942d743b38a9e19242c4850318b216ba0eac54f007e0ae41cc82bd07660754281817d02921d5e19b8ac8829310cc0a443b38a9e19240488589039e16bc2d5828906a619ec3ab81d70766015c738477d86c60d8450d417d978205f45fc45038c92162461b8443803e00d473841d58c923e3c1d98589039e39c400f828a828303940a041cf8b1219241c083b3083d00fe3248089039e00fc22181d50a9228ec3be86a7192e014411e911716da31147fe85350aba40ea221c6490a9a04ac37d86a50d4e12e428182ed078208f44fa41d5888600fc0e7816f03aa08e411e80510c92217437d86eb0d4e07d41489117043614e4140885912422ae413b817f129e14344a6485d8112153c1d780af018240ea0eac03f03aa1df632486fb0d4e0ba20eac1d505dd110e01f8649059e1f8c0ea82ea884f293c5348a46882325e4534896c807f073c01f8ff1057222c44fd41d388be1df20becc071736216c5f5403f807e05f40e786490a9a1bec35185af00a61fc4693417d839e192401f854d0df605bc02886eb1a3100fe0e7816f0c92325401f85490a9e07540e982b90732036458b80af0b5e16c400f80210d56162466f829107a6324468e817d10ba0cdc42c417d82fa2d4461e8f3282fb10cc0398149866e104455a403f8c92325472c81cf02de19b437d86eb0d4616bc2d58053110e001413c80d9010e05242b382b916da02bc841867b192609f40be842704360aec01f825319320abc60e81b921c2017c2394149910e001434d86a502de0524140859d1926095c64c83870d6d05264438279010e001435386eb0d4a14c429c8149097a057c84681f50572068c0ec8443210619ec0f1818502fa086c15d803f03720abc5834c95839e014464a854f1a4d346615c8243006a087468c4c95839e014464a8d2781b20ae40574c958c921bec028816f0152090c01a821d1929346683e8c92992314c429c87d3031605346744c3d9bbe09747a4427f8c3609fa379cb2f16761bcc5944c1d806a00c48468a339a4a0012039cad1131e01cc70444e18762107a0e7ca3309c215340e7812b174f12e439fc6ad05d5073e2708a33203e0224324873f13f6027c19182d5039e16bc5d3869d163e34620e7c2d5014615340449157046e0d6c0e784b90e1a1a7c7ec8067062d1cfe270854d14660224324873f0646297461e84b90d5216bc02884b9183a12ec34f86ad09223f64295821d188f0c5c18981fd02ad30f608f8b648e7f13845b2811f09c2153451984b9092207642a6816f039e41a425c84bb03ee12340c5853689c3192427086ed17b60b3c39f82ea886317e46258430974f0d6c0e987e293f71bb43248a3b012216242d78051048640b40e986fa89c328cc80f816f0c922e9c2708bdb14761a9c2818b6d04fa09944fd83ef050127ee132827d188a27ec1ed8274978f03042b24acb865e2b2a541c6b515052db623a888a89c313845d38a33011219245ed8c7300a2319c64b83af0df52d7612987d296a332445374b23898e22ea560cb4b06ea2c724a4c4f509d6167233fc5890c920e0410f8c368bf30b3462344e1806a2e9c01086491466162c2d782430b52407c2fc84e113ea2b04591833d0cfe2522591d05d067a2162270c0350042090c0b784e113e919fe88b86a71fd113865c385f116462d7433f905d059a157c29c828109c12c8e5b68a3716e62c8c5b5863906c6421a33fc54f16ba417429c82810cfe112444983b1187a0cf45e345f9806a2e9c01086491466162c2d78243203e1bac5a880af01820a2c2b0870511260ec437d81d505d6413435085f909ea13a42ce45f98bf22d7619e8b9e96a3162c01a841d16ba1d4a2fccb510bf12e9e5198c7517b50f7e1ef8dfe936326c47f18ba6978f157c5e34d238cc21f8268ec1d5032928ce3248a33225e3962633cfeb157e319a68cc3130eb60c5a5fec6cd17ca1aba0a4c5310a7205240878bfd01fd33be1d18abe96bb192461b82908c4314543104abb95760cbc5ae4cd9867a0cdc5484cbf862e03e43574ca981820e32648cc0704ee2d2a633c11505d531767d88c911f8928ce519914e98971b3c32d4c1f983e16aa61bc28b07012afe16882d3006d295652a8abe89c31b3c35784e10ffe3036100838c97cb0b5c5f24a5d80d22972221c053088530160ff819289bb137452dc4d10d5d2486490885894ab298452d855514a92afe5308a55148e298c2358abe94670a8c5194be585b200da585cd8f098e380a582c1cf032928ce0548be52122014c0448649160a30141df8a331476325c5b2812b17bd28ce6028b050a9a05bc3248b0b181a04ac5198acf0a2a309614086fa9617153432484af161530362a68649161530165828053015205bc32483c9006a30141298c930df5) (ReplayFast.packedGroup 6 0x954061808d0116371c6cb80950cd6308c3558ce91b920d741a5889c812b00b412a808f1b9e11740448d570116365c0468dc700c6030c2f88de71bb216d447888eb06fa0de432386450d561b7c42088a719d235ac04b8095080a37226b5c08b1b2e030c01580e701d235ac6bf818502a9395e34e86a1018602340458ce906ba21ec47e8c23811e0234611487b90d600b412a808d0c1e19ac43d8de70b7223d26f3cdc70c36376243dc02d04aa023c6f38d871b9e395c17e887a907b123428e84ee8d330234045883c80e31a6403881aa9bf70d2c6f245b79c0a16dc6e64da982d236a2698cc21011a376c0478dfb1c0a186c47c8d3111d51f5e32787d6a0c7193c2d44cb98a960f0465c87f09a2b19441e38d14a0bf0aa4827c0d9015940fe2c682370fe140b658f8cdf0795407614389dca007011c0ca4ffb93da041c4dd498f82de06524c0c981131d0c6e366831a9fd3191c2c783ca9fcf152c03b4fe58bde314c18186ae9fc70c4c18b81fd197e31240ab4fd785a20ba27e7c6510b5532462a583c109651ed6648803683f707ec3da45bd8bea16f27a0c05d00be018c6c24f3b83d6078c6bd4f379e823cec22d8f369e83115c2328f409f8f12347d1c6cf029e13ba76ec5490365035e2a68edc808f011c06b4f65853e0b02519ca33074a00123ecc48d0fb13d6602b84b29d27053c0c849338d661ad449948878b1e221a745c64f0b613a1e2a684b88eeb11d43ba4e49838e06f47244e579cae3d642da8f649caf16e42db8fa29c9b39340e181bd1cad393672681c71dd53a067408e309b17362c7144e859c6e3a1c0df8e929d033a3c0df8e849b173a040df8e8a994300cc0ae4723863e2c7210ac0cd038e32843918214985b30b4063417f82d205ec0bf8d8a9f7b08042b24fb784560a2a7d9cd0b03453e9e06084809f2b07fc0ad4c8182ea31a46404e4b877e00da64ec0850106392a09fc1e5193a04fa5b3c22504a11c6e07690b102a90a4607a82908417056c0ac80c10e350826166805505d508161028b6712c2081c4ec4205841227fc102898e8413082c10489189f23337c38685ae9da7190c7694f8f81da05627bdc1fd02b53de60a781928f4b093c121449f8f4a0edc24f4f71957e00dc08882ea9e9316441e885ea94c30b345308b5c9e8b04ac8264f338d5a1a8427640778dd601da78cc54b08a53b8e2c785e69dbb3f64259472d80b21bca393c45f08b2119c7de410d8e5a1c9c0864ed781be019410080c6845b420c145822d06ed1c2e0f9870a9da716241e545c38496170a3c0c7990f013a9e325873891bb237419b886291bb237410b89009cf309847b74e7780ce01940c948d18d9e23421ebc19f07ad2136431833712022134739c8dd042d217e1f08f96909b1b3c363884d10be0c7c440484d8d9e0cdc195884c9ce301a403386ab0d3a0c5a737c487166f2cdc36b4e6d8ca232e42d74e59a0ea192c7d987a68a471b1c29141d38aa6074a443c641110d345e3298d168fe3193c3f84af38ca22bca704c6c91429113602f901c8897113437c844a9177020c45d4d75856e031a6b7c057205e04c2291c5230dbd35b602b83c89ad30b4c1754d6786ca108269ec52b0af934d633586869a570a4c1544d2786820cdc4994d1d87960e542f74ca38112023c22843df994637d41ef8e169a3305441bf84ee992b054418b4c9197ca312a19fc147062d0cc6410889f06622182199c33f0666202a06bc0d7015d319e2c583bf0b5130f61d185a8983b16c42d5858b0791206628a851b10312db6355869d06292d6e2ef86ae96a312448344b0784a60c42579c58d046e16aa576c1df03b603bc0d04ad180ae04d2560c2d920d12ae65608b7295531634221492d817e11fa0d7c037035e24b2546c493076917f636785fc86cf043c037417982f20d9a039cf451c2e09747b8403f807e01cc5468aa9173e417419d899c95532a3401f8b72952709046334a8d867a00fc03983410656258482e8aee94ff0cbc5544a7d866e2a32530c21d0fa5297e19e8b5a94ab0b3453e4a478a1e2a4a4fdc6ed147525b61e68bd8929f1ba43728b46929b1b9c3748b3a92430efc24784b8910f19841e5465b8d96196a3fcc08b011a0d6a221c64908851bce04786f28f6b08041ab42bf817a0afa2bac5e914be0be2262ca5f0ff1115637d913d03b510ce37587cc8823030423f429183ee055a110cca9057d01ce5ed803f807e19240398549044101ce01f80730c9215341104073807e1924039822184421bea138c21f052108860ed81df21f20e620eac6ab044213120e8c32902930cd453f4073857220cc0e8854f0dee075401f814908aa0e643da888705ce01cc0be82390a72192413887f714a2094c120807b0a7210ca138c5a50d0a09c41a084108867180c70b842784c23dc2039c03f03a205240ea824108aa01ec1cc854f0f6a0af429c8c1307220314633847f20ea05f42c587b5170e19242198073124217c430285a50aea2bcc21383630f8d24862d488b187460fa2443c1d7209a442a3eec1f701ea05523dac7130c92162433f83cb0cf621f222ad117023a0b4c22a41cf83f241a20a4c1d10a9e075420b87b50342046c1219155006a073c1e983c902fa052459f8bb114c22b445f98cad04ee3de23dac1d5082e074401f845583ae41a40fc8398882f00c43da41d18572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19543f041ab816e00c412880b7056238f41578e2b1a220ad471683531c4600cc0158025003a0b741a280e300be0c2407f829f1c6233ac8128e391c6606ac39d90a91a5e389214fc033053e41f4719429f806600ac012801d016e0ac471e82af1c56344416e82b51c5a0d4c18480ff092a00c47ec8e2105e2388c672829f01c6017c20384391c72157c62d900f1c6a0f6c8178e2e887314f4263879f0cba2f0a20dce351c620f9c6b58d4c87430b6407a830906ad0ac605b802b0062017c72a8d4d04a6173c1368e3a817317645ad40b7804a00ac018805f1c520acc1558e3d1c5602dc146880f0ccd02de71482ab1c560ac471685c706a600cc0158025003a0b741598e3d006230e431280b71c723ef424a8d2d09ca03fa05bce29055638ac1598e3d0c4e38cc30782b11c5a171c1a98e23068a009471284e31c6a02e405b80e3006615ac29e81ab0e82069421c841b0aae0e8425e90151c61171e714805f00560ac47168025018e0aac7158031214e0a2a271c05f1bf50e761ce82ab1c51137e22d846508c238d47188e33011e197a123cc3907e638bc1d483e707fe0ff47188e3b1c6e337c2ea8c7d007104ee07084f102763a14714413b81c213c401090b71c4e34c472b82471c6204ec710427f855e09fa12fcd0f04be38a2006c00d00424002006c37f202a134c71b800d1c52175471d83fb1c6a037c49290b51425003680a84e31c42137c25e837f0b66019402f8c390b9638d473f8eb904be38ec2e385cd0dc638f415988bb001a388c7168e8501160d445fe83909cff172c71a845b1c7a339c71d825f84be058c7134ca3872e084a02fc05f1c5239fc6518d4c9d730354712421f843e0a6c1464eb584c2353273fc05f1ca5340633e848298bf08ac14945978182120a0a1c5d504a502760b48e2480bf030402f8e2118be027412b82510fca007c7138161030e38dc1348e3b0f12175471783dd1c61027662f805f1c4203040a581610096389c13482471c75017e04e805f18bd0276128801f018213c462f405f813a030468085cf0baa38f4718859708ca03043c48e2f05e20f6c71a90b71c4e050c02f8e2c9a03093c12c409d8182027262fcd4d049a332471d8d4d18be38c41f085a51c5d33261368d4c99870a6c1614b6d989640522dac1fd02b90e760708d0e84b3037412984f10096013450942478612091c12c8e34848f1e2c71782470baa0f6c7184247848e094a17ec70d049b099c713414381be38940f285b5124a13c476b8e2f003e38e41ce8253098e16cc0a1413b827638b4712816903ca096c2da8e290f16037469884f11c5e3404178801f073a094c2d98d6b1c6a3b5c71c84c7028733240a1413b827605166b58e34827739fc02fccc301be0dcc09d8d3116da09641db82310b59004617a8e20801b07c402f82fd0016433c87390ed00220932005c00b001a05120f3c1e503ce38841848e2c9d4b03746a680e11d130f9c71a45cb81be42d42e54e858096172a740d0b509e2389c0108e571cff096c7144e578baa0dfa72ac06501ba031a697c2f1061234bc71041bb837606c2156c0e11c6a0fcc7174017872e079c04282ad002e31548ba81bb081a0dec71183450361394e1308e289bf70aac8398e2a9bb70eb480a4dd984da337c71d4adf87522b7a6b5c3db0f1638ba680c4631a0238e2698cf6909e134be0b4840a886f10dc8484d0188ba115c7198e35011e3b5a661c9251c5d328e0b185cb84b6389a2e2c5cb0b89320e04f81de990332046fa83e71f2532061ed83e11c19216642c850f0a3614544b8420f85d2413402a8130808706fc021856b041d2d0e5b58b4306ea2c5263ec4d9099e1aba4aac94b12aa25820c0c1811b5a05b475c41818302320a5abcb5713ae042454d497991e225e2634cbe50ffd31860bd816d1d69106620c8e9c8887110c752842d1c69110e21784291c6508a611484429847053c2984c1b80ae04da5d6cb1f0e1a0aa25a0c6611dc52cce5998f2f04da36d2599c26704d2375a590c35b03f20d52478cd2f1f3e26f2475c0fb036123a657f8b2f06ea2d62465cb3316060dd45af48c998d2320463e48c387ce0f6c6fc48b98a5e149c2af40238c06008a45ac48d1ffd0776095854d03b9229e37486e5112913ee45384fb0a1a2322453c8b50a0222e244fc8e91185220e24384fb09391846327861090f71924463481196423a12308c54b0782328a199c33310220ce442741cb8c22072a30fc699182514fe20786370c3e14fa011c903004600bc850837e9083191c39545ff811e023463045b98be20fb466145b7983639fa1c4ce531dce070c744402384da008a1bcc64f0bfd008e01185f118ee240a1aec1c31ca90256430832f113d008e2f88095004600b446f82510b71008e60980c3004602f415f8c33185a1eec3628bac812b0d741c485b5184219ac04a887b1a610d761bc85f10b6a023404588410b6e3b0c1ae484190820de62f885b5011a022c609837906b52106061838e8ea3232c7404379812a1a841bc45b981860234045875119d116de44f8883005a23c412a85b711321a645a045b790820dd42dc8dc8812b3084335802d04aa16dc72b809490f7308443d8e57012a23aa420c08d0116376c6fd8d98812b16e404a43898186304c1c447518d4234022dac0bd0ea1101616a87f886f31b6c4784095805a) (ReplayFast.packedGroup 6 0xa2a181c50d0f8d0bf63c385ac85bb192c7ee42b58c1619043e480590e9d0ac66d8856b1c350ab61c18ccf01ea0c5214fcabf05d90a1e2d686ab05d909ae1e18cd6841308243b4425f8d221a3c3e84259859a1f4a126c2cd0b0e10c43d742478a8a160a113cce50635089608287d083e700cc010812e83e307c40828107137107c64f58103156105de0f88e7d02ee36220f8c16502da35c20f6c55517ad079e16a8ac0839b073475d816d1b5d07360bd81691b1906ee19b893c835732041f98dfe834f1b2463b90591ebe0c5466f8a5b0521069637a85ae832f30fc62081cc83031934329848082ff05fc0c0416b8a421fca0b3c3bf078e12c45ef413b8ca216ba07fc10f105103e613b8f80816f08042b1409d8c8e0a1c1c0409b847604b4176409381b602aa02fc6e70d661b0202ec6ab0d3a0c4a00bc43d2121001e22c80cf085614f40d387410e7a069438c8415000e026a008c0d50eb9003e812844a801b19143ca400b813a3534729800d013a353400580931c59002e04e8d4d00be002c126400d802e004404e8d4d01c238d4729800d1c6202746a6845b1c7a178417e400d813a115c2328e35001a38f2005c011043a094c36680bf017a02746a6800b18720c0c0074017802202fc05e809d1a9a002c61c801701f238a402f83030616099c713821d001f01740078e2e802f02746a68e53002e017e04e8d4d0fca389c00882fd01c238d413582511c76089c2e98246802f38b405b8e29002e017c717800b010a38ac11280871c66004405f872d1c4e02741338d4c80bf004404e8d4d01c20fcc71a4017802e00440708e3480bb087456f40178022032404e8d4d00ba005c71081f1219e42a4178800b00be0bf471286cd02ce0c641238e2305aa06ec62a40b7802e09141884017835602dc17880ff0ed6389404e8d4d0612079c7168397002e0d141bd8093856a024a00bc09d1a9a389405b83091c5a005c7158713049902de02f800b02aa02dc04e813b1d4a004209dc19509b638c207fc0b7013a353461c80f91c520bf436580ff1c6e134483082510022038471a8e25016e03fc71b84d71c7215ac07c8e290e8a032404e8d4d061205ec0f38ca31c5903fe008809d1a9a03841fe8e34816f004405b8ea51c6102de008809d1a9a1c5c1564011813a353405b8e3b002203e471485d505f9004600881aa81fb12040099004802303f405b841b002238f404e805f00d224746168d0f213a17fc4ee808b011e38ac7118e330c3622541a58e2d0612062c464881c81fb02dc71d86590835038e302870c816f332404ec09d1c76008c02f80dd04bd027604e813b1c69027604e8d6b1c61027606e8e80802f05ec06882f100ba002c02f801709be024e71e826d04ce38ec71385cf0e1900562c485ae802338ec008813b0b9e394c6a640138902151c24140119c7619e4334400f801e0f84718400f828638ec12c8cc8801b3534006800f00be316a007c02f011e008c7198e3b08ba339c718400d80d2394a005c05f00560094019800d1c620274711800b08c6117422b8e391c6638d420f8cd51981002e0058e39013a388c0068e31004a00ac02f80931c6a0f9c72a8d4c801700c40058e29001e0bc4128400f801638a400880131c4207cc0068e31098e027471180fd01f60054071803118721c2c39a877f03da439c0428087001e38ac71983cf06a616cc68882550c520c2c357401183da38b40068e3101c6004c71080110e161cd43bf800b1c5207cc263809d1c4603ec00a803121ce003c1e785b304aa1ffc469400b816e003471880ff1c7a16ec0098e2103e6131c00a80e303da002c87340ff81fe05ac71240ff806602140438e2b01fe38ca0b5c1ed002638840f9800d1c62131c00a80e302d22b8207fc62720f9027604e8e290056017c14f409d832e00347188013004a00ac018805f03da094417882d901fe125404e8463018e2f1c71c409d802638840f58083002a038c04e844c816f004c17b8e20801b00340098e2102d6003417880b682d70bdc714400d801a38d4015805f0cbd00360199015002638841588e3909a638dc00683fd1a990036006816b1c490ac675c803306fe16cc80a8495097a004c710801501c630e40f9845921ce020c0058e231c5203ec0a240118026004214fce551d6907b6012802b00be03240634013802606ae71480f984b6098471381631a99004e07a8e23010603e407b8015187202dc178830f028e0c243578e2d03da06ac7188063053e02e42c78e3d074234442328e2b0562446c009840d072e3892158c01d019205846ec8d4c835702dc07b80f918720c3c35780310bb6094a0a2c5db0bc61aba05bc03104a1005601880b704a2051471e80151c6206ac05b80e30056017c61c82f105b20ac42d985cf0bb202e471d8c4b01f238842b28e390f3e38cc3138e2b07ca0e7471a42b1816e0a7e0188252828b06ac05b80310caa0ad41578e2d1c56051412882530f2a19043238f6507060a2a0a2c0b7006209440d582af1c5618a415a8e2d0caa005471880b700620c2c12985e5053e353409d8144853f0f847178fef1d1100560d580b718720a7c719801505ba38f200ac033006200542f0862305b20ac216ec0b70062094414f8e3303560abc7158629006630e416c8b6c8563312c01c429f816e101c019829f1c7a17841bf429f8356)) (q (ReplayFast.packedGroup 6 0x17e430e8e7700ca019c0c5880907322edc08088b30d6200a4738876907060a9438986f91936151c4a6841f070231d42d485f10dae20e43f38799110622243dc8d669013325c65785490df6194462f461d904617e403380650c3a14c40c9461d90460cac442833700d2096443145f9995620f430e8815101a0cdc73885f91011187630e88dd0656049482688728c3b148430e88f2907b30b4655806b00ce205441e880c995732ac61688229957208c25e806700ca2374092818a994703142b08a5c854b325c05f82a50df5327645080c511ba1da4643d0191821320613382611e5921fe43f8dd4854b0a943e682c298f301ac0338caa8bf3325c034806707ba17e2630ce791c292036195880c98ab00640138c550485317e05f806900ca006401382c304861a041874c55992e2242406c88106822032625d05514ba31c25dbc06700ca2eda620cc970c161f3436d8c9b187f1a7445b4c3987e63612617c52f1ced30b62958e7697bf154437d4bc3825629fa30ec1250c392ede08e818a94bb01ac034806707ba2002480c12b0e7e3a1a41ec6cf107922864508a5d067a2402459c50f0a0a22ca52ec06900ce2edc1ee8e711fee29725dbc885064a22825cec529191623725bbc06700ca31846c18b7582d2369a17ac2f505e63b2a542ca851e9d2db616a838c96c318d432b866e96b7269c1b78a1690bf19a41e5446988d2384442f8fa8831b0494177818d07324134822852101ee21ae0b1818a8bd73d2c1308de083231aac35086a70d5a314c2f5418d824a41341779047031a2d6c05e886b216a06425adc12505de411435684b700b20b4c5ad8e4a901f3edc1c0446988d2203c7014b5b85a24112591c64f0782152c65d4a7f8a9a12ea502c58d043a16aa2dbce0b1f760f9c7d04389871216da171c2e308cd1a3637c81de87130e240e381bd1c8d119e3468ac886ef0ddc69544618a8a125a22dc45b08ce11847dc4083810642e2470cfdb1145021e36784ef11c21a9435685fc810b021404080871cd11ed67ec84b88bfb17f43da477f81061dfa02fc36500bd189e0478a050c4d042e020810a940b0ec452a4439985e10e4720842f1dbd278653f8b4e8c6f281431b89e0961703a409f4b078952404229fc5850cae14fa570ccf5183616ba561c6c918612b0622387b2951f1ba45a548cd9616386a0f5c8cd03c607ac75848cd919a3ab2545cf3b1b2607946bc48eb91d63af40f18eae91d707ac0f28ef286a307e41a888ea86eb0dd44ea4a8585ee3b424d0c3611341043e08781d694fb31e47ba493d83e22454084893c94b707f41cc9146838707f40aa410b81ce070c0854a2783ee075a0e7c1cf03ad1f4635782eb01e62b7a3c0c0e1090515a62a38475089e03642278cdb0891100e27c90310f02100a037c2d900dd072e37386e91509017e244819f0dd2017c3e88569039505ae246816b0a421f2442a83a30965288e1bf8b6094172edc31b8b7693d7162435749798c6a18dc55348f191e225e44f78103156926fe0198021026d25c61bf88e092df0cac577495f951627540848b2e86eb0dd44ec495da05e306a49fc48d114924964928ffb020a040c559492592ee245c084893e86eb0dd44e448d38d661ad454748c396ea18d45bb48bb9bba2b5244ac89515320cd44ae4895865e0cec49e486f99522c1a426c33d14f918764268c8685cb187417248698d421a9c3568c5e81ef03dc2da40fb81f606da42ac113024600da156c2d90559203e1f288c28dc7151437147ff81c234020cdc0dd03351fae14e8aa48eef152c42a477581121dda38dc64b0ee9060e0c1871a8f9314847e347b18d963d220bcc6d302f111de2a384768e9f190c3a7479f810232720fbc1f7144d1e56817895e8eff118c591462385b232fa199c641186d0cc619983308a23188c288476b8b163be23afc6491cf51d7635886b515851d0602a901687d707940b4821287c7151c2c143dd8d3e33f20d5c1ab19020fac1f183dd1be506ae0d5874107ee0fbc6fe47419f120ff46f741ab83563e2a18dc69d0d561a8c18d473d8ca241b239dc6c70f61170e2fd85c28e6b094c386858d0b551c662c386670bc908be127822e8b871b0c1e685c28e171acc3e846e38a5212d2360c549137d1a5e2a485828cf3161c3f842258d660892339c105166d197e2a28d3c8cbb151c6b946598bf6092c7b041ab83563e92326c60718ed19165f4819f141518a66008c090cae301a313cf710242413214cc371012e1d7c14c46258cd20dda311c50512dd150e2a1867312e2141c5ce4617882e33d2307c4ef01da1d622ffc057095e40bc09a45e38c16172a2ecc2cb06c20b920d3c6ed05aa0e0c0d38cce8ba7337418b45cb8c9216aa2b8ca2305d1124629486e0802b190c356848f09223fac00a84a905d9072630b87ad08461ef40e4857088630b3421845c787060b543f545578c86005229eca610ed1113606a844c863301e4390430f86320c3a286caef06522582271c6770df5137e27f85550df9135e2e78256898f0dc41b28a2c88bb01ac67744578d6621a221ecdf3085637c221ccc2f1da9106e00f80310261105683e844a881b118c26383ce8743076c02781d8873b03cc34b437b8f0e08f409d41cb86ca072a18dc3ad0071059e11e86f902ce21bc176431984c62cca187cb3304c2096c6e2430b806a) (q (ReplayFast.packedGroup 6 0x30b65988ab48e2b1c5438c4bb58d221ae45988bb497fb05442e94be58b1a2f2e129805c976f1ba459748e7870e239a5cec33715992dde1c3839895db1b3c68c4adfa16a062a55fc769209a04642fc492d8d5624b24cbc337132d2a4e45b8a5d89561bea4d9c0230be21e1c41188b692e343d463285b091370f0444d8c90925b1a74496493f8bf2162c218492d8e6a0c5a47fc58b12e123ee50287d288f311e4063429185220c4247bc48d09e508b6116837c91e7063c0c980491fe5091e29582468973062c3c484b88673260419c8466844f0b541c18ccf13ba351411348ef897e2032473c14b0621237618b82cd02ae03b417548b3825a22ca25ac54b11ba12d425983bb107123762a5848f097e20e41e184ba887b0b5421e835691b73d6425a48ab862622ac18b48d781de06da468c2d50706351c66748bd841e106c0a88086853318fc14c48b3823200da19fc2d9067d22ae1c381569143051c01b46238c46311a172c48702120b9424e48978e861aba447c493106919ce07781308a27144c33948898a3a24fa1f1c47507c519762a4839905720e4410081f9188a19740ed83a111152216054854f03b51b065f086c111ad065e04b8196808f047c0ef81d9008e22060fb818a90ef123441a4873824a4132438c54d03bd10a621c816d003300646448429085e3572431ce1702da3b9242ac743062d214615480d905892116095873e80eb01d43c9483d83f20ebc622844518151ed620d82ec81630364058401380261ed2043c013010d17f600985fc8c4f004c313416b802605aa3a0c0130e811f4600987d09073004c42a401580260052360c0130d810c66009831882cf004c0b342fd80260bf2126c01304990a7e009829e86f7004c1bd439d80260e7214bc013052d20d600988fa9057004c856482380262b7a396c0130e59206e0098c5a902b004c634480d80262ff23c3c0130f0d035e00980d69013004c4284805802635d23ebc0131ee106be00981ae8de7004c37947c380262a4a218c01308611cde00987368f73004c5e5479780262afa3afc01319a911ee009847a8e87004c5f2473980261f5a399c013111d16fe00985be8de3004c399461d802640ea2fcc0131fd515060098fec818f004c0634037802600da25fc0131fb110f61488314873f0abc1cf43af9f4e3112112c2cd1bb5085e2c78d1c8393144c11241c58a9e01da0e0c555038a1e844d9879703821f0a0e2c1c503921502062c65301520aa205fc0310de102b61e3882b097101e60598c3500a2155a033c6af00cb004c03c405f8c9e401a014c64b200d009e1dd9064804b03b40ab4019887a3562009c0c51142004c0138019191a321a00cc01900261b240148c2f18e100660148013185e009400c86dd0a5204d43a1861c8053004c10b8553004e00a41748c79193900a600982170aa6312c46e4027802612fc02f80270052309c0324029804e017c25f801300520b246458064805300a411e8013017e182c1614029897e31c4013c01320b232343648b9d005217e401340298026323410b802911b9019643983291029017e033861d00ca05fc1d780130a5202b402f861d897e208a1d7c61d097a0eba30ec0131882187405f823d0585187625e84bf002623742fc80270d9231c22fcc4bf192e006451d854915da193c153402780261b6c2d286dd003212fc0128135100a009c2bd8c548b7b0f847aa44bf802630bc82a83af9ce6004a035c5850b79017e033806502fe1d0c2578b7700d60194635805f07b60fcc6d443818d1e1a5459b42a5847a194460f40ad992e31ec39c892c80d3193c7ee405f80d6019c0328cb3148230e476c40298aa62972013c06b00ca21dc74f8e9d07c235c2009c0ad0df2004c4738029114201a40328019004e0a9415c8845070224b4342854b0a9e10fc40d88db061e418c3a788bd106a090c35588f7193e1acc1758639112e040402f438180d601a41c083af04ce098413683f307ce3d4479285a51ec10ebe00988e7005202b41c0846b1156153c41a86f91036228415282b9075e01a403284bf1b2e355c0df8da2897f004c4738029015a0e0423588ab0a9622f4285806700ca096c25f8dc11afa14c417b8ca3110112fe05680290026239c1c0846b1156152c45082a5057201ac03480650032009c121861d07d212fc298853905ee17e230ec013005201ac03480650b4a18140d588ef0a6214e412585f984b222021c0c2a5005201ac0348065070237446fe82631c2219ec3af8e130b7623ba1c0c06b00d2099c130826d07010a9600988e7005202fc0358069090623fc2388601054a099c13083819e523dac7ad83e10b4a3d52152c02911fe004c4738471017e0b0c241806900ce01946c48dd104b60bdc6df8881047a328c46e40ad992e0e02009c0ad054a00a405688ff0c0217e441a80c5017e009476e85451936151c00988db117a22ac37386b308da0ee431d888d1e36070478340ad805217e441a88a1017e006430e85451936151c46d88bd115602b43dc82b910891ee61dc86b30dce01941b8863f012e310c84d83fd1ab1187664b87cc8bf3325c2a483818f9a0a9664b80bf11220b0a014c3411046187401485251ced00a630e806700ca0cac73b818b101200a443988d118d900a62fc832b00ca019c0c5810111661aec01488710c0639ba014c6bb1142) (ReplayFast.packedGroup 6 0x9b46b9c2611ec20f9c7b54d6788d20be42f5c26d04c217ac7bb861b1ec535761308f768b2f165c1c888a3193d33f6575816319f90dde6ae86070cc60e6417482d10ed20954177834f06ee32fc398802100ae00e4617907d1ace358c12d85b886ef0ba43b490190d561a9c177812106ee32f26b1cdbb1b7e0f6c6dc4d1d9ac6374204ccd1d1b2e371c6ab80991b4535ae13382611ad33c941f38f289acf099c1308f311e46186c7934d5d8c0e35726b1cdcb07b6373207bc2eb01ee062a6aec23d1ab62c1c1cc8985930a32f23bfcd631b22367c7098e051c3a033c3bf4d599ab241644d74d598472090411e82c3017a1f5c01980c11a1a436467785a30b3616946ac4d5ba1b233bc12085a3047208f42cd85a507320b0c68680bd01821f5c69780331ab31b6466b909302ba1bec0c582e70d5e15441d8844a9a9b09842dec5bd07e60f9c7a845bd8b7a3d6a6a3ce6307e6398201ec03d0076002a69ecd591abe0f6c6ad4d1d9aae37440678d1c9a63228c6744d2f8f0234b61a381aa9a3b35fc6cb8dcd0efe37522dccde71b9d0346068821288d316e42344d1982da344c5204b7596ea2902689c3f307c23b62680c05700b20bba67ec57103120bba67ace0b1bc2186c70f471f9af6368c38f8d92979b11c419343bb87ce3f22135c4af077609aa28bcbcd0a2e13fc4bf4bcd931a141c5e64aeba1f643d417748538fca0944174885305dd07b60f68bf6930b1da416686c9070e1c3446e46758d560ed22c8c6ab0b222baa07ec15b1f2a082c0608581050203f416144fda09a07bc36680f0838311c4359888d0cea1f543cc86b3038213f44c24207933a2fe41038a0c9583413c63a8651047a38fc80c8d2a898f131c385437798ea194411e829f056e22441e483a5158238fc80c837699df3824297857102c6283a5f4c47103db07b45f447df8bde3f943f287de864f0c9c33a4ceb8cce3f92673c2e905d6015480445db8bb60c5a66dc101179306345dc84cb0e152eae5d5850b09f22f225d5cd131755335e3b4904d19ab0b3411c818504a60c5a664c5a511da0ba2660c601180532fe63a823d145328a41774cbd873230d41c84cbb88da0ee42014cb38b92094a657c3b9079a100a645c6e50c6a083a614c7870e863122009ccb90c220f042a5864f12420c840288013207e02ac06d907d206d083e10787c68a031aec28087c69063184465c87f10226048c3c3437b86f639b2282c611024a1a521bdc23f00250bb6046808905510a7e619823d053e0484088837b077a310a14fc23d0ca60bb414f86ab18510a7e11e8c3305da0a7c3558d1682731e3c09c41678a1e1414556409b82ce30cc11e809b106224841e38796990f1a242fc873898f7193c2f68e8a84d709ac17549638a0a258a62bc50512191a5634a82ea98871e5c1744c3b8bda16c261cc5390eb12d8648081dd077e1f0a583cc79059e4064828903d048219ca49ec3bf0f2d07c649e81f112e923fe2388b6090d31fc43088c391971026e61d837b02761aac04d426b8d5a09aa114c58711fd087610e82288e731a2439c485d86c6322a3e7c6eb0f9d00a623a8028874f0e9c58347778dee2172344c58b18f50d3e1a7886881ef0c1407b44df891e1dda12fc6e709bd083e344825e83df0b34107401183d20042003c1ef000d2e868428fb691bf0b345ae4015984200520b3cc3302cd0dee619837a9013237c404406b8d7e01aa3e1c7c3193928a602b8730939f3e3c6b48158934b26941b88363139d2696514836513492d6e0958cbc916b161c45a4845825621144bd4b2b9f363ec41f08e1a8d7b1b2c35586bd0f2d2c9635586a10cce17ba254c6af075212a46b64aeb8b262d6a4a8ca3f17421f1a43bc699059e414408c88768d7b0f442f746958d5a1ddc135c2d1116609ac3cb41c98f8e1a4435e894b15fe07244e445138c061ba434786950dca273c595851312a12a1e37486e5190e315c4e78097164928ae2a48aeb0f2527460488c43150e0d8c50b49a7945627441b189a694570d941b88a2a98f308e43da4a7f84020e424facc79054627d2507c399135f33e40fe8192933f283c4cf8363135d226e327889a93970654076819280e303a4038435f93960d7a1aecd8b1c920d747744107820e252a2cfc2eb183e04c42cf80f0945f0dc451749c586a207e409cc13905d521c653f8b1710e11df63be89c4995703542394ca394b60e6410084f2993b0ba417781270f2d326e10081fd09d525be19e896e920f241c4a24c97851a325a3dac2d10f69325e1c287c4941f0dc41b28a0e96932f1c2bf46458c8a2d22648c58718d123b61df82d1116516e62dc88ed1bde0fc46fe4c5b8f2e2d6e45982ea93732d6c62d83711371323638b85e885cb0dbc1724a43870a290a645c37106da26ba644c3850c39321e37486e5145131ee1de9062941703c4098497992f22b4a461c8c30c76282a63cc05100aa077a3ddc5870f760e8c8514c71927e1da2636c6ab0ba531ae24a8aec98d30f048314c5f897e12ca62dc2df06da2d6a62ac58b091e40ca494c9930c7224a2625c37108ad310e1b6836116b602445154c418cd23b4a378c3990afa1bc42c1471591c61be45098cff0b061c542bf4c398b1616344594c3581820b0a5f2c69d0d561a8c35485d301da055c0fe8be494c71ae45314c2f81c20b0a0ddc3410375)))) (q (q (ReplayFast.packedGroup 6 0x10b421b9059193d10de11e8436885b10b429a84c70b2e31dc30dcb071979165e263842d0a6a181c5838399085a261429a44cb8c0e094a263c42d197d10a64a3842915e9111e0c88255061d10b621690190ed232f4216843785d20b4435586a72032111a216c42d047a169c26383b709ea01cc2cb8531073240a407b82c305ce044405e8c8714ca0e6416180c101ee044408084cb0c0610dc0b98cbd1fc21bea265ca071772423c53384cb1895165e11e84c718ee1b6c35082eb022232f452181b32055131e2d2842d80e610b4263839901ee0b9c11e82c301c2180c0b98469068e376c366832b1631131e27a8073047a131c5038bd31772423c533848707320dc466d80f6898f10b42978c7720821b6c35082eb0732165c6bc442d89ea01cc2f8842d0da614c463a85a3073243641bb82c3205203dc02f80c105ce0444532843720ce1bec7f08390886f0e0c4a789a51c861f1a216c073047a10b46018a07177214c453390d906ee017c5c9846d0772025c735442d8b461c246ad421588a641d209fc5b510d504e61738cf480e704fc575807281fb0d1c1ef40f3879211f44584073827e31e409c86d30a22180c29a84c701e61da45148a1304aa01ca079c13f18f204e4263823d01e61b4c28885350c060a347c080fd0e2e0fa207ec4370cce3efc30d8fcc81e708f412081390da604fc28886030a6a131c140839301e619cc07e856700d202cc73a8f9907be0be47df9015085a00cc0988eab1e3e33cc10a467382721b4c09f85110c0614d42638f991c2e0f7c1f98fc308fa1a2480a40f3898e04e4369813f0a6a1444140904d059a04c401980f314a21792317d04d041219cc66745e580720f7a223c13b0ca21bec6958053088e413a263c139027e32fc58386d30c1a161c36985350a220a0427e8cbc848b058c263413f827e0914263c2ef02424002122c163027d087e177812105d20b4480c876919f9026604c8db4827f04fc17482ef024240643b48139043e1a9c560421f8ed21b4c46e413f827204fc10f8244884f269c4a84245847a109c6178244884f08f464f860302e61b4c2ce8e1712fe1c34213449d8612109a137c47d166a321a10fc13f047a327c10f8377048b16045e382c2843f04e4369813f038318342ce82810b4616941bb84c6827f08f41cc82c301ee40a4173813f018234c209fc23d073203dc08882c3017a04fc12085f901c240a411c85e50cc6094c1a38469074a17aa09fc1390da614c41cc80f7022208f416180e101820b9c080902921b213d430185a50b461834803813f21261f9467a86fb1fc21e9c1958d4d00322bc450e8add15ee0d8c645413f847a04e4369853121b20e6416180e10b461694803860d048203dc08880bd0f0e17e4064818505ce040481484f50462180c17890970d9a199c4e28317048a17543d383b5090a04fc00c826f0eaa1e6424e8b7a827f159c0af8393027e0fcc1f08f9d1a12186c7d5413f9482321409f80e91e123c0c30d8f04831316d41cc4139838204e417482ef0d56062439880570b59062609c82ef20321da40e0821f183e304c37c864f0c5e06241cc817d0b063b5c2be462f85d20b443b48251061d04e60e0821f027214d42888575054a2c1c575827102fe266449589530c0203e22bac9cf059a339a09cc1c1043e0a944c685670732058c07b902905860b9c06080c90aea1c343328139030a0d0e5e38cf0827303dc3148d3102be0e4c16f82f1212e25dc1a181390eca18bc4758ccd0e92084c136871e8aeb07041528399058602f40b180f7022209043c39029047217943f286670ae9179605e87d70f0e1b344bf86670bca1bd461e498d82c6087c298859d038226322bac5750bd5263614082a5193e25fc314870d0cc63dcc1308e1892ff1b34112866718fd25de0af839305be0bc484b83430c52198c4e2862f11d63c8470f874901a123762988a0e87d70b343668313070e0b3436688dc838307041f586e5a25a0bba1f5c1630383087c2f886e507d60bbc6b38d8b0e6214d465f8057211e31cc37c85830ed2273c29a817f0a22266448b897f12ee07044c64d8b87d61da450783eb05de048410f82e90d4e40643b48531158301a45608cbc9acf273465f8c2e939b1da44e68a0e99fb31ec1de8c130fad273617486a70a6215e42bd806901c2273267ac5d11bb50fae10f82410b4a0ddc1f5860d0b0e14d4288828109fa273c29a860d0b0e33d40b8899c99eb14d42888281026203c42e881aa87d7087c37283eb06ee08f42d1860d0b0e33d41cc902901ee0b0c17381110182199c67e8cbd1fc21f8a67ec6cd062e17bc0c28ffd044933d61bb85a3047a1694306859d0a620a042638c9f8326296c67c44c7a1b208e4313844b17bd0fae0af837721b209042d18239047a1694306858707260b7c2ea87e519ca0b0c178904d13ba02f406080c90686040409c87d70eca18bc5e38ccd0e92327c2b38399200e1e9c6788309076a13d424284c708720fac2058e451dde10bc77544c7a11e2de426389e2993f14c40d54377847a343210fccfd06ee087c36d86a105d20bac02a813101de327c63b8cbf197917ae2f58cf4843f33f41bb86db0d420ba41758c772082340c3318cef02220e642cb8d671af21cb410f8cf48e5b08e43964cf599ea098c2dc4d79868e11a26b3c663047a40a46b38a211aeb) (ReplayFast.packedGroup 6 0x1bac3828ed30762171209fc23d0e963b4a065c0cb00e61c4c09f853506ee169438282f9035504fe38980730c0e3102065c71300e61bac041860d0e0a08e411e86271979020e1cc86071ab101ce03980cb010604fa0cccf991f260ffc6fa40838106032c0cc807280af015c50541d39b823cf41f38f38833328a43408c728197020c87a80ca81f319f40cc8c8d187d032e065808300e615d415c88c90732414417590d9069e0d4435081d30db614d42888811122e244c48489050c0603e20e9c0cb05d61a84163904d00e641441cc835106e64364041857511920ae434281d303d629fc2c041eb8c1614d20e9c5330a861b7440889171226242460c8904819701cc0418055026200ac01986490196074c0f587e5044a1b841f185111ade407c2f242258a6a0a0c8208d3483a701cc041805505ce04c401980cb005614cc164822507be00e41f486d103a50f7e039808300aa04c40158033019608943f285330a860a0480f8c8d0ef61ffc1f4422580e607ae1cc83870c39032e34285a50c16181429a80390355020e122808300e6032c09fc2e90d56172a065c0cb01ef03dc1cc40cb85ce044402a808300e60ae41cc9029057a032c0c98c9f0612296c09f81eb0cd61b840b8882b0bd507ae1868281093a08e44d941d38dc21674140874707be10fc3b9413f861a0c2409f867d03a504fe2f386a3027d074e15583e8833319f409fcddb0bd1032e03990d907320ae481480cb19de04440c282250cee06643cf81eb068e020c09f828302be11a43968c9303a5089603980cb0106044415c8399027e0894141c4750d06334483a8c9283d701cc041811105720e64065813f05ce07ac112828305570be480a85dd19260eb2141c07321b20e6415c9029019633bc0888185010604fc0f582250cee06643cf815f08d2318c39681d38df615dc068c0d101c735d407140d198ba074c06842258c921a1a0f5c6830cfa33442f482f9192504fe15e87e50e1a0e1c324901f0e5a15a46b6802f1a1d032e065853081a335cc06840cb8732032c0fc88a281c7098c6e683e51ba103466eb8de11b6235846c788cd0556033417b89f6819701cc041904118ee0e6415c902905ce04448158ce90cd63a646098c870821020e12280828157032c6e9408381a21da417482d30312020c0c9409984c2096c6e0408381a20bbc17482d30ed21a9c03986810df6062409082bd057202ac80c908305a20944342867b18261f5c223866d072614c42bb81991cb21e7c0af8083074610b404c82671ad10346068904d05d60b4c09f839881ab1abc2c5874081a301cc08880e30d02111c28080d5031203440ccc399032613f429840d1888e01cc33d868501c60ae42d285010d020be464986fb01aa4364814866d0726020a065cf5707e63d9a041c0850896057c0c985310ace15dc004806104c22a2c15980190106354c6d98dab08b6033c239408385662a2c030808501060bdc6c38d891b1a117c6554083810a020c4e0828308b61c9c0df8f0a8013112c0f58009019616e46d18d571b2e00640cc40cb8896351c2de80cb01a21d342128513065606fc50389ed13c627e41dc840f1ea5035617c8c9305ce03541cc830d0449035618b86cd068d020e0308a8b056603542638d7b1b2636ac067808281ab2a2c6a98d511a9e357c06a8082801300246d18d571afe365c0668b0a801307ac6a380090b7b3c441f98f128013032c01d80d10e921d3485484250a26102c0df8ec11d8e3b340048ec48a273bec77e8ae72015140603985a505ce044407190d90d0a19ec340844702be06ac2988399030a13f4280844c89fb342c0fc8edd0df5113607e85671e820ae4814839320561e7c609844d151634f41598cb5098e187410084fd0efd140603982b92052038c86c86850cf61a04223815f0726425c4e2879f0c0a169407e81ab00c214c40c28cd70ace1a6c3e68577089a2a2c69e82b30efe32d426384fd8f4e116a263c0cd20ed0ace15582b31bc5113613080fc888f182c039442d84b609846ca8db71afa36fc6d08f37151603a415582f708990c0e18182f705e63b3a181c93b1e9907260b186e480e701cc372816300e505c654f8bd309f22ee207ec5bd1a3901ce21680730ae203f451482ef1ace1cc40109015035501ce03980fd149610b40b886e1088e1b84181899512fa25cc24386bb06562cdc377894682e305c4216807301fa292c2f884c70c1a08f42cd828100d2299427e8b070392301a263c42d01fa416411e861a82e301cc07e8a4b085a05c4370823d088e350c3708b07134a0c0c4ca897d1312070428044478c063302181c57510c507264d2894f039107064c9863d124d05c603981c1047a03f42168a4b050218342cd84fd0be215d458389a5088e05c44ca899312fa25cc4c48947124e144c361863d0605111e306859b0b4a090450585d1086f0ddc0d541c181fa10b482c8cbf0c3503f62168073086e131c0e08bab01fa1da417482ef20321aac1688121182619cc223845d0b5919ce0399019134a1da417781010be2087c532894f0b2e2f4c5dc84871791165e84587c683830e6450783870586159467840fd886e10b464f81c100e62eac216904d0222165c13780fd14420fa22cbd04d022201cc16681c1085a2eac14086cd04de376c1f4449d893a385a0e0c42d098e10dc0e08c9e898f)) (q (ReplayFast.packedGroup 6 0x1bec2a28d2f00e2001c074823d0c0e063437586430df615141a38fe700f21f944e784ad08fa23240a1c34501fa353417b89071a7903a6038800701d230841df8abe81d3001c03880e90e9e0b34375860d002a2942074c2cd209a1bac82c86c9094a27aa038c00700e2050c17485450d4e1f34074821302870b1c30f8007028601c412280070a8a0bfc45286a50f990bfe1228071000e0b1c17f43459482344c1be42ff8fca0a0c2a287cd04ca09f400083db05fd0b1e122800700e215148268119058e1f342d283bf02e6008c2fc42c7800e413408c82cd048a01c42a2818d0f9a407c34d870d11550916003824500b20b1c09cc61f02710b1e122800700e2151482681190b4a169c1df85f90df6008c0b94245800e01c42a28ba702320914452848f058e187c2fc42c78a8a0e641c385650af909161638007068a09140388545174e129429490d905ce1f9411c8d7901d20a3403880070b0e16a437a805f031a273c23482f90bae0d3e2f5842906560ca44ca4345848a001c0388545174e129417382c71af2161c52886f50b510b1e0748c2e848b001c038852901d215140c68d0d048a168c3f18cbc848b168c30686fb07d6099413e83db0baa09d2038c00700e21da4174901905de304c476807105d2001c12286ab0d5a0aac00382e90d5606342f18536855712cc37c85ae81f332d407c8b74848b01c407482138ed207ae80c8cbc831303f46a6825b1ac503e60b4837c80e303e4003818d031214dc039828100e201643e68239077e12c462d904d20a2304a038c1eb01f2001c0c681890a6e01cc140901f00e107ae0c485a501f218143428007031a14dc696418981f221d407c800703121b6c350869d05d612bc45b41898c1603e60f58007031a0624039828101f218340388a21113611f41f44071831a01c409682e70472091462a8212848b2f94819869f0e1a3f8a0c4c1eb01f203a400386dd0d420bac09686e10d3a1e041a382390b4616940c441eb800e08e412081eb095612bc2d383bf0fc641346098c5a83d703e400380e9068e1e040f584688427187c62d41eb848208e42d1859b0313436409f8c5b097e0ed478c907481f303a4003813f01f2050e02c813984720efc62d40f9800e03a409f859101f201c409c812d047212fc819413f817a0b0a09cc0f9000e03a40388c2f05ce04e40d582f9192633d209cc239028606aa07cc007031a34ec29b40e9800e08f432882e905a2406469582e905de04b435587f1209d032e235847112d101ce310851680e31cfc25b40578a961142021c5570de61c12006c00d1ba20fdc7aa400d87fa0fbc6e54007800e2bac122800780e2003400382b900e2010c039864100ae198433e8347019614d41f440cb81d20b2436d862b0f9e1a741a74057800e01c402180730c821bac34380cb1da61c4c1679051212e1f9407c86d10b12015c3a740cb859233443704071808601c43da800700e6190415c82e9203219ec14580ca80e3010c00380730c8219ec038905105d61c4c065c6ab079501c615e86eb00aa04c430586050b3604fc07780f10e26333c368404380e601c467f800700e203dc08880730732010c382872d0e9d02ce70d82611ee901c6039800700e20ba4177901905a60b440908641057219ec14582c680e3190407b839900aa044433d82c7008702346448712801b33fc0394007801a001c0398a290aad001e006807319fe003417482d30ed2001c0c48192800f01cc0218c210dd6003417486a10d5a190c355901905a20bbc09082d30aae1bcc407860d0fc220140f0821f209e0a5404189cd0a620e6437d8577138a0bbc0c2860d0b9e001a021c00d05de048417482d105a640643b480730dd633bc60986430aae00dc37d83bd0aa1001e0af8d6b000e21fa008c25b1ba9001e008825b1b7a35f46ca8da11aaa001c6df40119b6a368c6ab8d9700863742006c07100e6032c00880e90a6a18bc3f282cf0d321bac8288055083604c4077835b0e9e162432187d11ade330c3f186d10876003407080b307d103a682882c90f9e35bc3a740718022032c34c807320a20444038874f074617e2059c2ab068d01c603980cb20a2044402a80110e9e1cb43f0870504721bac34c82cf00ca1f4411e85f90c8607ac1a28139058630bc2d980b30bbe03041f487250a620e6437d83530aee038c038400781d206fc003407198ba16dc6ba8d8f1c0601c46ce41eb81961a64039905100aa04440328011208204e6321874f0e5a1892041c2f90b9a1f82008c59b0b4a090406580730dd64144041860d0022282c2e88535086d004603986eb019608e412080830c1a1a643eb80b3047a004464f40b3a0a229544708cce802301cc041860d01960b3c120869904721f5c0f5839b0dd6414409c815f0b66168c2d2823d072614c40c285670f9e0e6437d8cd10aee02cc84b825119860d4c06480fd1e8235345458d3d196a089404082130e921d1486690a900220ddc6c1837d996236121bbc40d08163662008c2f7049200446c44083819641442cd85a5048208f403986eb0c0e020c0988a0b00661b6401c8d0d035508966fb8cd31c01032e0658225054a032c03987130e0a0b0c17c80e107d10896065822500e614c43e787130b12190c1a7c87d0e090b1e1e5837d011e0192112c0730db6410463b869d197a1c4c323885e83d7) (q (ReplayFast.packedGroup 6 0x10e3068076801b005401e80070d96003417782eb0d5a0b4c1688127008606440ca800709b6062a021c2ef05d61ab400386cb05a60b44093815f21b21f942d9847d097a0e4c16f85a5048208f409f86bd0fae17343a5839b018203243c7818b0f0a010a04cc60904c20d72021c1411a9a32d410b82251a7a07a4106824500821d2484490cd01ce0f3c6cc400d807a001c2c3800d00aa0b9c11c823d027e0432006c015000e0ba40068a13075635b2006c0070d960ba43568c532032005401e800d0242010c1e88c130f2d010e003803d002a1b2c17486ad18a6003409082d12032161c078847d0bde010c6b685a10de600bc04c82b7018e05342798553054a35ac16d83459fa62e5c2358bf485b736fc12d8dd0854b0cac5868af916220b6c57f409b8c762f3204cc28b0e5d010e09082e905a21ab480c86cb0b0e03c463a80430731003623e853910b235bc04c800c80ef0ba418782d104a1005601e80770c1a0054177905105d6304c1698344802b00f403b860d000e04b408c82a5027e1e1c04d82e711da005204dc60d054a04fc246847d05d217e41df903318fa11a203bc03d076a0bac1778007031a026c120813f00ee0e621dac007007a04b443b83b507bf0b9c45a43b585d20b4400383b507a2304c45943b585d21aac08c80070d960634429848d0eb217bc25785570ccd049e00385390eb20f44120861f006d010e3658ba10086049a0e1c18509d101de3cb82d3038601da1d5c3d103210d162fc8c670df2248201ec03d05673bb40034297857218741bf8ca2807b001c15e803d0ed2413410482cd0d9e0a5c3b982b3068a0d3e29c8ce70452282a1a2c24d0a790c66166853911790ace016802b03de407c46f4297859a3124324859b116a162423f8d3483bb0bbc17582d30bf103f636582970bdd03ee100886b0a723cca072c4e107560d3c8108ba0807b00f41da40ab81fa0d1413082f7196a08941598d3d019a09144fb403d831a214c003848d093202ac15e82b90c3e12f416f80c703c2296c18c82ef20a20bac38986a119460d3c07d83cb057202c4464901f07be0f8401e81d301ca0d740ee890a87c3182400c890a8797340422e434f9ca2221c44943198732046409682b9057a187c0638a5b031a214c003848d015602c439b820107c20f2c18c908307c60de425686fb09c61a041a743e39e6605fc276883520420e8c00683e304c200621f1c9450496259a18ccd2306320c2c1bf43cb800e0f2c64d43e1a0ea409c21984ad193502ae15e847e801b003405543df88722514195896a879712b43e643b58aa21f321d8c6eb204a1bdc34d86a50af241fc27987dd03b507960f181e5034641e40dc438996b6216414042ff8a921d1c17f8c4486fb160c070874709010de62578d6e86ef039c84442ff8aba187203cc0790c110b1e449844a83330fa438880f781ee066420083f507f637ca135c6eb0b1e043212ec2390b0e04320e9c94b049626420a0c7510c120f84726800b03a606fc741410d8cb6223c01b40e581ca04340a0424588c611646fe421790da35c20eec44308323a6a0e9ce8d07c23a3a093c6cb19d503de0cc80f707ee0fbc70840f79bf20ff47cb40778d420f4467b88f6800f001c6078076800f01dc003811d21f503ce3b49019072101de00381270a9e0e6403b904d20a2271a03bc00703a603cc07b812703ba14cc1cc8be1042e045403b823d190e1a2c3038984818b080441e407787322f842a780770ed2327480c8035052603148859039058507760ee826b1201049e0038217048a1524093823d054d049e16381270ed20972163c54905de27d43c942a7985e2d24161425d8732406417486a714760a9c8858c0a848b001c07b80f316c214ca0e9c0f3000e074c5f08549073203dc29a812b12023d140ef81d91a02458451d826b054d074e298818d0a6d03ce003824501e615c482c86dd0d82273c35082eb0256150c3f2901302fe260463040f3842e001c12e80f30a9e1b041de83790f8503ce12e8007108a074c10b86c11a0203ca0e9c25d042e001c36081d30a9e16941de83791939074e12e8d01000e085c42283c9074609142d286c108fa01cc16381d300e2099c70642c7800e09742d28845205e09143b4815902fd097617f825d042e001c5e182450a221b048268115058d0bfe12e80071786091428882170d82187c3e18033058f09bc0cc425d800e2f0c12285110502085c12e82c7059a183467a81aa858f001c63a825d03562f0c34b859d0502085c3068cf5050f0b3c65e425d800e1b040038bc30b3a0a0410b876708f9091608e81948333066412283f107e6385a122ce0d07f23f0a10bc00701ee085c324860b16c21b6c164869b1475085e01f800681ef047407b4139859e40f464b88a281d3198410b40cb8c9216342d74079871209741ae4015850e04b417e4007800e0634575801480e3032c4c5846d12c9005600a807119fe0bbc0038c211992155a00ac071000e0054219807900b212c4826905105d6304c49e407980e21d3c00a800700e21a1403c818d0dd619044638537203e34b203cc60b002b001c074801500b204e200ac0150e9e01c200ac5a5000e063407480710dd6187c03c85890c1a005432182390482020c62d83b5083a231c30680830a6e11f40d5421396ce135c7694079800e01c437586070c86) (ReplayFast.packedGroup 6 0x9c40d4821b027e00f48128005070e30bc0ce857e807b342c2618fb30ace09d403186eb072607d40f280cd037e199c10882bb0e8a11941cf400180121a9c174823d00121a9c174869b0dd61a940038001204a0e646519092801300240068007007a01142928f78808b1b3c1668209209a1da45058ce7062e161c386403d8a3a1514444803d08821bea004c0450c3e0af4006800707320024292875b0325002600680450f9a01a412087e5000e0ae430f80e707320b7405880ab00120bac12e81311ade00cc076839108f60dfc03b40ed85d60904003800d0572187c073813101de00cc6b780ab0a8219243f28399016215741c28297083e0dfc389869d0e4213ac141866b0fca0e6422680e59a3203e2004c2b9000e003430f80e70156150412087e5073202c43368c270ace0e4c35086ab059e0b9c1a8879717420e44464855d19463ccc07283cb07a215ec390866b03a60022055cce714b60b4c0aa4069800e003402282b90c3e039c1cc82ef05d203cc35686a114b6157479985250e6200843d78296808b02ac11e804520a232f2022c0ab0c3e003400382e700aa0b0c07080e700d2150412e80450a4a04440c98cf109ca0352022cd6f0089039e28e85450de10116613860d1112011423440ab801a07ac7ef82e9000e0e6401e8cbf18ea30cc29283cb193603ca01ec51d0a8a0df2006c007001a1a6c35382eb007a02ac82a83d50db6106c67384cb062d02ae00686a705d202ac11e80cf8dda1a9c17486eb04e2086c86c81a91f6607d40df80cf0b4a05cc3018a07135209dc4e940cf83523ecc0df86f70d461bd413285a90d0a09f4229842f13c902ae01e800d0d4e0ba411e86eb0dda436413881a904361e0413e80ab070e199c2b082bb051e0c0415781f5019e342c2618fb303ca06fc2b5882f0e0e0d044fe40ab8dee1bd437580051466085201ec00d0d4e0ba4003803d16721a6c37586a500024094055403d801a1a9c174823d001a00563768cbc800309e43f28000801b001c00a90550d8e0f5436d800d209a0824166841b1416339c6598316801b00541598007002a1b1c36d83d520aa00342d28a28801b0054003905507aa32fc30f8541001a193c36386db18e6166c14386ae802b00543b4823d0079038e395826a807b001c00a8209209a1da4006803d0d9e0b34530834f091a046430880d4807b00548268101000e1b3c16682090ed2003401e864b0e523a9c1cc8383070e25343158887049a407c302843f0b3e1a1c2b08259029e17844a488fd1206008c460884b1076227431c8365041d00f600a82cd04121da4003813f04b90056071803d001a187c00a889301ce0bbc17590d9079603b422540e7802a038c15c800d007a415c07380ed8d0a1a241bf40e791263fd4225401581c60ae430f8015000e187452d80e705de0bac07d839881cf038c15c861f007a001c3658015001a415c076800707a21b2c15c861f20320ba435686ab0796314c7db8887082a1a143ff84c481c700f400680e30f02039c4498ff521b2112a073c60d0c3e0ba435583cb20c5038e30f803d000e0f440ee803d002a003400380e30d9603b2071c2e9079631ea01ec61f01c6001c01e82eb0d5a1a84055c2b91946187201ec01501c6003430f803d01ee04440558685190d02ae088864b0572001c073805521b2095c25e82390fae321c1de867b19c6347c09c861d0732235c52d82010f3e057c05540f7800e14e41cc8c9b0c3903b6173854101aa1abc08880ed0a7208a2073c00705de0ba435686a105a630e40218ca30ac1038e30f803d0c1a003407380e305d5039e00a861f007a18340068c87022214e43c083e881c70b4c64340d19f6a0eec70f403d800e1b2c00a80d101c60bac17480550fca00f40188223123e03f2071c0070d96064435583990cf61f7a068c007002a003406880e305d6015411c803c81c7003400a80d1000e0b4c2fc86ab03221694546841d0fca2c92068c0070d960ba435682d3043e30e201ec6cb05ce0e7441a81110a72183a00ac00d0c3e1a5400680150c3e152c394860d0232321a00ac00710d20f7c412400d800e00343b4904d04120b34367801520aa0f5463b8a0b19ce0c5c2e4870c802b001c00686cf059a00541d6837f000e00f423e800d209a082400a80d1059a1b3c0718259028a133c2ea819881c70b345058ce70bb50346166876b1891005601e847d001a1da400380d114c24134306801481a3001c00686cf059a0824826803d08fa038c0c6877308d2003400382090ed24134071818d01a1038e07182cd1169038e098802b0631021616d826704c23ca2006c00d010a001c36386db07aa03462d18bde810b003401e800720aa0f545148c7503d501de0a18d4d01f1010e0e184f2802b11a41bc83e8801b00f40068257002a0bbc82882eb18261c4c169804311260f2c11e87050cca253c53288930c1a11f407b84f50bd6269403b86030bf62fea03bc597180d010e38990d904ae039c39687050cca183423e80e31aea17ac7088e0b1c06358470f8dd7085616ec5c64015801a00f400a8007008601541738077008a001c1bf83ad09b2139c0c94045808a04c203bd0d905ce015412b8077022208e411e813f0f0e1504357866901ce1cb43f0828d010a057c306847d07d2137426a80d081cf183423e846880ef11f429c8d6f0355))))) (q (q (q (ReplayFast.packedGroup 6 0x39540c581010e16293c597834d17750ab610980cf054a09d411383790766088e152894f0f5e299413a86030d62066c3e386bb147e085e5508b7e8337053c1578525225a064a067c2a504ea1b4c0cd80cf0ca20ae415b8c3b0c1a1ecc1e38fcf15e60aa434e8293011a0ab43c340cf86aa084c13a82a50336085430180cf14ca088c1bc894f042e1f1c3ec86b90aa62fbc5e68bfe84472774667828d19ca00c447381b2819f084c13a82a50336180c32482db06f2253c11185af0b62032c3558cdf16ba239c0bc80cf0c39088e16d82bd0f12088c25584b10329088e589822285b70e0c4ee8ccf19ca0b6a10ac545048e2c4c07084810c921a141b4873511cd066e15282750da6066c32882b906ba18341548bad1f9e352434e90aa8337084c1d9819b04260e241bc82a50c061ac44a7821514ca1f1c20986b920361b545f7846f17fd08561c482a5042a084c13a86030c922aa42d786ab16ba088e0bc894f06f2265c3e3419b842a066c13a8399070e1b4c111813f0c1a163472a8253061d066e10a838901620a9413a864915521e342d782530d0a1aac34e858b069e239c19f8317007206c41e9819b030a061c180419b872620440cd81aa8727279433889ee842b08541aac213076508561db821307120de41528603129e08545328354842b0854109895d04ea1b4c15e8789061b0654611818a842b0edc10a82a514ca0e2410983790162180c3698392842b38fc109895d057a1e241298213054a09d48488c9307660e64157818b060a0c3410a8599061d0e4e3068a8706e10e2615282750da627741468e3f0b1a088a06bc8710252035a1bec6ed050a23ba1bcc99f10ba0dbc4d043718d62108c3e386150d220dae24d8337156908be16b822e86d3159432f4365891a1484367814f0d6d07ce24687f311b607cc576812e85fb007c0188e3f05f90d763068c3b00a6307210bc94f02f2085c42e87c686ab2ed43e34217842e298c3e34351925a16aa1a7c14f0a4a08a2180c05b006e050441d42af8a4a053c0c742a584ea162415286eb0aae0efc61083c70e863124157830104bb084c19b825c863300fc306430186021bac13a8557054a190c2c483bf18420f1c406830b894e1bea180c2750aae0a942c486eb077e30841e38743189205e415783b70c061b5c10986030fda14ec19b8acd157a2aac7e88ac885ff13d442c8f790b390ba627a88590b3a257474942e793ba333c58f82db9a8a0c42169c51b18ad0b4628d89628567143c6934283866e0a0a157c6430dd6231c152c2a5056e09d46108399070e031a152c275212e155c2c486431c7e316461b42979c7e018a148c6510b1a1e1c0518d2a85070a0c50b863f154d0a2e2a887e2850f18d431d89de850718ec31e8a1084eb084c137c32b066e2a02135c54501ba01f43c484f10a56048c25d426588da2e2a05ac6d3016a381a0cec19d03d9097628a88ae84b30e943f04255963e2142126c29320bd05ce30690fb02e612a2109c7690425088e2d685af0c92183210fc33d068225820e1c67b205906de0db80310385085e10b8a2f13a9085e1b18365135503a632080e880cf1bac03341c1925218d40e041c98c9e0722071c64701c5085632481c9205e16ba090c111024200da109c00112dd0846238888c841b08344f3848b13d1083e12a8d031fad0836244848713e1081e3218255042628120f5c3cd0cb107964648099100d065e0cb8a450c7629aa0eec52920b1074e3af900e839306342d741c3883e0cca0cec47108da276a0cbc63f0c7a2e5a0c8c3bf116506361d48cc682db412c014406585220d5a00ac065002a00da049c093089103ce3738bea815702ac0798a3482ab40f40aa88a281e702ac0794155851a2c820a6c0a700b505161aa8b21071d03e6449837f006a03e20a1c4f50eda01ca096c12d18bd04e66028cf8826307640ef80af018241a2095c4931f5d049e2aa8b8482331c3c5fb40fd8d42445a07dc6ad0ce90056185801481f3165419940f7977e34845dd400980122fba079c36b135103b63738b0c81cf1e745f940d59bda3e1c1f38f84819f1f1c4548843107d02ae1b8836913ad01de03b817b02d2360203bceb302da3692034c4fb117e239427b88ce80c70a2c6204015883a1d4a006ca0d040e2e6c1b8819680132f8c2aa8bd0800f2fe45f5855517b100060e48007000200240068be10a920e641c380150dea1154022c0d9018d00565f0904d022a31c2006c0090ed2001c000905d1e8a00540068c77209a1bac36782cd0c0e1c341898c93070e43e42df9074802b002400080150f9600fa00ac0090ed208f40008009209a04540038769027e24fa004c001000e002436083990a4a0054353909305d215743f28c450762324a00ac001000e00241cc854917c228ec17f80c511222f8417f83990d820b0c07080d9188a1e4c51584cd09aa03cc17380d48013000400380090d4e445c17582e90256003440f860b047a0054004400d8a720e22004c001000e003411e8c75186615045de901905de0ba464e83a30d420022006c001000e0034776803e801b187c00087c30b16008401980070a822d8465e9053059e223c35786c7001900f62388af6801b14e4306826f190e0662004c3990e0213cc1008c108003002435382e9047a000400486a705d21bdc37586ed001a001c61380cf21b2) (ReplayFast.packedGroup 6 0x4205fc253017e33721f1c94f1662108407b8d0487c30ef41e2874287bf1b241e384a3077e225a1e7c6630c5235740b18e1e879725ac19d8b4e878728d419d892a82e305c45a28a0717a609cc5dc43bb865e28d21c1cbb302122802173c38305ce1b344684395998a41aa155c6cd110e0e545a040e98d9a03a2032c2d5055627741c186cd163e01921dac33513322e4449543b19c12069c5bb8aa510250eb666a86dc875729dc56443a9955a0cbc5a9439f95ae0cbc5b8436186c2115a1cec389067624e21cdc93506762a421c9c55f051d0e264ad8335152d0df63868c4686e70dcc19d832f126d0dce54a833512b10d8e20d835d84a634a46234355833e3bd218ac55f13020c521a7c38702a60c421a6cc811b850c560388f3e86173c341308da08603009451342fd89a218b217dcab30bb22cb217cc55f04590bc616c8c94845b001c754406381ca260201ac669045a107c01a806285d3157c003847d068a01cc29b8fc085cb2c242b642e18abe001c7e541298d921aa43568622804f009c3dc83c3025212ea16dcab306c22cb2049c09314320d8c544409386da0d84516406b91fe130403540578a96024c02b42d392da30020fbcb7d17122c9c4f183d71705076619b8341123506be08f898f015d02462a6811f03b202bc05284df02de062c0fb8383035e0242168c24f0fa503a669182f901d109fe375827e85971b343a18313062a093c45040df82de42d406f845283730cf40dc42bd871a303451142b38a42058c7bc40d7867e00da051c0a301ad0abe35d833d16bd0ab63d0888314bd0aae1c1843c854b0a6c7f4429d8a9a047c64142938296064a148c14b03150a365c3901d129907ee1c781fb18890a1e054854f1052076c0778ad0814b046c05241af850e06ba144c6eb1d4d0a1e1448808809f013c695427f8b1e203213cc337154509d619b886484e70b2c172425d806631aa117c593045d009e2478026849b18ec615422b8b0e24b2114c9d11371089e42689e0844721044024219937a025c5554215850e18da109c14f1f4620042928ff883e7323c2508ae305c22ada0f3cbbf191e2f5a0dcc337152d068e19e8337109d013e027824c82e714840d14167866e2a620a1c3371579005e00b821314d90466322811880ff1aa43518c6c808f2f2c2d74017802e13d415282750da601fc01f8167008e194415b8c3b0f120bfc39e83c7077e0864044829d0f7200c41114047802e13d403f86d3007e059c15282750c0602448418b810a9a011c40c862102861b3c3f983c7077e045c3a187b90f0e08bc0b9416785b61a5a03fc017054a09d410986d302ce194415c82b718761ecc3c481b905d208ac10c8bad0c1a0e0c03f41b982ce0adc36982b90ca230ec3d982a504ea06e446386ed043106e613a816705721b4c3288c3b056e1ecc1528e3f212e34aa0b3c21302ce0eca0d4c3c7077e30a20d1c48d0f92053c1bf8229077e0aaa0b3c017034609d40b3825d16ee0d920d1c1670a8a005c27a81a3185e160a0d1c26b042609d40d185450162005c27a86490f5e07cc169892305a2025c0d486fa834708543d7830082cf005c10982b3002e1b4c4198017042609d40cd80cf866e059a023c11f200602ba00bc0cf054a09d4369803f002e068c23e80470ca20adc39e8c3b0f120f1c1df81e70432022414e8743044600c43dc853702a2089c45a827d037201c40b481f4844f18341a84223852200dc7e7822f0c1908663288c3b056e1e24154822b0c1a35220f3c11f11020f62023c6d3019e068c00b82a5008e09d206bc54d0252077a057c54d1699011e048803f027e011c0f380d9162e02bc00f8129196e035a0f3c03f186a04fc048876f03ee2d440f382fb20d22944018801d0066174c3dc86cf0a6d011e2a68046842f0cdc56941a3819e1b4c01f801706020d5200bc6d3019e00fc152827505e2084c30182170ca20adc61d8789076e38fc81780170346086210dce0d04ce3cf210cc94f04320dc410d822306c22cbc59d8b3f10b62ca2111cab515562b2442d8ac484372b4c1b08b4684330cdc4bc41a3819e09d410b8405199e06b4402407f80ba3f3a00bc651052a152451d87fd0fc6080c3bb807f002e086c0028279192608648468273193215640d182bb0372057c13f911d0815085e06782a50426085c11382230765089e048877c844709d415280cf042e02444a786030da600fc53286b108261f1c15786d50699085e36980cf007e30bc13a82170d9a161c2a48583188a1c5484b82230a6a134c2ae881301b21dd43a58e4e844709d410b909704261df411142178da6033c01f82a514ca09d41098603027e183417e828d13ba253c3be87c7057a05e2067c2a504ea033c2c38217056e04ec3d98789044e08ae32882a9011a161c09d86cd1a2a0efc1be8d2b1a22140c649830b0455089e10b8651019e161c09d82b70f660aa413a82a51c7e425c149421784ea033c2c382a5044e420c117821306f21ebc53286030d62253c10b82ad08261f1c36a834d027e05ac1d9434d8d7628fc5bf846f179d05ae2c387c9091a14840b583d105561bdc1e3880c8603091c16dc0e10901085e13a82a5019e089c4a7821306f21ebc5328603055a1f1c35d8217057b0ecc157c603129e1f1c34986910d6204fc15742178d62085c21342af829e253c1cc8373070e)) (q (ReplayFast.packedGroup 6 0xfc173855f0a62119c074401380a2180c28a808300b205e400c803f05ce0de44a687c70026265c0288017003200fc17380de802701440418019007e0b9c4a6805902f2145430183790f8e19241e08085002602ec4188123134641f402b40bb83b2024631c8216810b0a24041c05100b6006404280910a62020a049c3371561020e3018515147e1b5c3f786190fce1e642af81ed1a7e3f2c2b780bb0106024a05dc515147e08a419687c681273eb41ed81e68123016c02886030a2a28fc36b833d02ce06ec3f7861903da42f40488337154d02463018a3f0dae1f9c3d6809105ce0462042c05b00a2180c0dd80190c1a145451f86d70fde18642af81ed217a3f2c5cc853101261634634405180a2021202cc6cd203e18143d787bb00b21e92028c01915b200645ed80e5003200fc17380bb00a205f4035c58901be2aa42ab8c590665014600c80e5017601ac01f8335133a053c324817102a2034c4d181570e1a239c3e983dd0e86396c0288479058d034e0a786cf02e201fc01f80d282a305c40a78ff902a2185c56f41718c92407c3d78157878a0f842d288fb04850546367814f00fe034e32485af078a0f841de878b102a00943e9406b865e006401f80070abe14c42ce80d300d62d5c1198ea90c2e3d0a069c019000e157c298859d1a8219240a880d30d9a407c30285870f5e40bc0ea818c81a7054400c803f0abe14c42ce82e7000e19240ab80d301be3d0a0a8c019007e157c298859d02a20b9c0038d410c9203a406986cd203e161c3d783e1082e0632069c2e70b3a14c42af800702ae034c7a181710c2e09c417c8f7f04ee257a0abc55f000e09a4133825b05c238547b7878b1f2103a607481570e1a05ce473861c82af192467f8f4304b6070c7b74151924a04cc11640bb81ca006405d80ad026102ee00c8bdb003202ec27f8bd88177039400c803f05ce001c2af813101760e5435a80f302a242ec3fa86fd0f5611ac0fb415181ca006401f82e70b12039400c803f000e157c09880bb01be155c1df8a6f17d628345a581b704660d5206fc9a3083e19fa05dc6490782152c41880df051e02ea098c3351339039600c805b1811034e5268a53135209cc51640ad85661ebc0b940938d1220e4591405b80b60cdc564805b00320cdc35883b30126286c05685c717b502b631e860103961df4108409388ce346c81a405b80322fe400c805b012618f4537409381e62a0c3008a6f04220db456c405b80b6021600c8bf880b719b402d82c080d70eec50c405b8cda016c61a836500321804238866d00b630d407980070abe01ac3668085012206bc0cb84f51799021646890950126021435a875d194e2a240cf89ba810b11c4300808509fe294c31e8210810b15bc37e87bd0c7a1eb44d48a5314b20f5c516406b8c1a3f1423e83470c9e152c1e0883101be2caa02dc4710cda006402d801908e2180433680f300d602140cb8ad90d6a0ed2042c5872046024c246866d0c9e152c1e087f1015a037c4d1827f101a423c069888c80d711c4300866d0c1a01ac0cb847d1a6e0ed456c406b8c1a0f044128c7b0e9e452c1e7405b80e614dc003855f0f023f02025c5f500d5006600c804b0f960e7a025c0190756012c82a805b00320394042863d146e0cbc50d40e58a1613fc1d44085810a11c4300832f08ce0c9a042c8d308e214645af825f16c501e618d8a210b51016e561804a806700740198151092a0af440a404b930e006632687cb0032016c63b85a50b46105c4d190590d92425c618905507321c343158c4100961e0416180d9082a0f4c64986fb0aa2073c24b87408097012c0c3885480b7006463b85f120b2069c87a89a3082e166c2d185a507321c3461a87130f02310406380d9082a0f4c649805b0a66068417e81cf119206c404c891880b71bec61a851f0ef212b40ab9069119202644868915121e2444035891280331f2c00c402584a60c2400f8031102d006663b86c9004a2ddc00c90551862158c1618e5501b202dc3c0803504a6337c05f8e3f034900d602d8085002215ac13281ec803300945bb8c77034e00d403c83990586036405b80e5058603643c1856120ea0062072c77701c900663c0813100b6021400880710ad60cd40bd8019154504c61298f91003e00c437c8135026103963648795205e073a05bc54f0c9e115203cc1c5052e155a02dc30b04b6099c6d14035834e00945bb90590d92147c2a687830f020d1c16180d903be0c0422a84af094a1bd43278cdd010a03940384025a0b21b240129055186230d484b878107320b0c72a80d90ac60d1c364909500b601fc0c58035137e41f403c8d6d0b5e1bd405f818880f3193c2278ae10dee03c202dc1850612021403c801117d227fa01ac6c90dd6310405f83dd1f6d009663b905909ea1b240d38399070e031c3c180d9004a14cc099806300b601fc464893306f217c44a68561006a070405b85af0c9e01c43fd888d0f3607c44ba87a1130502de0e0893306f217c41db8ff509e612141f1899a80c704cc47881b4804b0e6482c851f016e0d1c3c087830d92009403f87f1033a23240e684af00c506760388981062a099c707402587320e1c0d3909520b2147c05b80c701b21e043c18309004a32e4008808500f2067201ac6430aae18946a5803480b7054417e859900b61e1a008c34d1902) (q (ReplayFast.packedGroup 6 0x1634018801f207e04dc30686c90a661e2c45c80e50391003e00786cd028602c4005805d029e02148598acf00b211f404c822700de25740c74099856605aa02cc6cd2166053c2c3865100b212d40c789bf15c2038c3c589ca810b02c402e81430a4e2f6a037ca690fd22e5202ec0b1001e1b3402e90b317b5017602e800f0c9a14c202ec14301622b0c5ed40538ca216a42c580d6809b06e45658b68801f050c058800b0ca201bc00786cf029e2d7403f86ad0d4e0b6416a8ae106be0134567860d150600941a885a9031e11c411f815109ea034c113847d074618ec40185530dfa1a3c69c8c6f206a17d41c187da809b053c293818e801f02c40078bda804b021445d402188e21e8a007c6c90dba0084005814300de003c328828a8043050c3648021001601bc328802500fe16bc11f80e9137e21aa012c00b004a0a8c00580b102860084129814b0ca216bc1c6805c804b1e440a18185030e02c4005806f001e19442a888b9009a276405d802513fd013632890f70df50086007800b028601bc4ae80bf001602c40a1806f001e40bc364865100421bb416a88230ee60954029804d1a0e0aa43b180988043002c058814300de003c4ae8021031621bc3c4409992ba02644ec832f137900863c88143030e02c41af84f5001601bc007895d076e22e44a6809d0042032c06f904f04a6026206fc9d9041a08541978c2c819702741d286690fc10276005814300de003c23e86c901be08fc1298034801f41640078c76804b0cbc4da8555136d003e0a186c902a2002c0378651029a345c2d780e9137e21ac05881430d92002c037814d1a2e03a44df865102a216bc0a58187001e1bb416a8ff71bb631441a4809d06ae0d6c01282a1019604641cf400f830e22e400783aa819705044ff400f8f22052c4df86510b5e059c18380fb054634cc00780cb0233026408c8a0281f70d1c20e80fa82cf1b240ab838d0625055e3288f90819707b4065907a829b05442c5807f0b36051c0c38185029a00da0a8c3bd078a03a2037c65101222b0c30680cf18ce00dc41c806f028e342c115818f14ba16a20a1c0b1130d048e29c88590d9e002c3288c65205e048c140823f0b4a1dcc01b87f707a21ec418384ee821b1aa4351858b01a5038e32885871a2e1d0c071810d0dee0a8c19041319c7e02b2091c47d002e1e2c1a2821a81af19442d485b10d3a08fc06b4047815a1944023411993e6012c50440f98c1a2bcc328823f187633fc2d5825300a61a748558d2a81e32bcc01b823f0e71037e1e480f0814f194400f823f078a029c06f40f1815a03a601b8253067d03960da828f05c6080a00cc3b3003102c6058800a81bf155c69540d38d9e1d0c5fe8036802719443068af318ce033c01b82530025033e328823f078e30ea065c22507ce0fcc7c640bf8f16065205dc28f0df502de2e782a481630e641c38804815b19442c682370b5d02463548d15097d021e0a5880480d7001c19b846680bf0ce4003402993020cd423340098cc6157c14782bb03da1554004865717cd004e36782f08017017c03580130336002c014801700261b4c043806b007e02b430b8163012100a6009808700161b4c01f80290162412c01083c520fa1c6a043c013001630d404385491caa0b0c40d80d908aa02dc00b89a30b46169c80a8468810f004c035909706f2002c3018733019e02ec14181430d76021c3e340bb817602c419640bb8016425c1bc86030162253c50f814281631f3c00940878dd22edc4af838080d70ecc005406387360cd419789568017002c02fc013130e016e7048bda80b31ebc0a7864f18f6238c1e283e10fa6093c2ea8086808b0e24197839c8017004c0058b77212e0114409400b8026016c0cd801300b6018c2c3800b00b21ccc02f806b01621be437b8c3b0732268c20b81630c2e1184316818a8163004c0318059054d01ae02c8c2f186a161c366902f12ba1e2c0c5806b0dee0e64182818c80bf004c02d806300b21ccc61a800b0c9e02c461d90d91036017a058c0590c9e151c61a8587077a0f1480a80bb200202c205dc6cd1836415c078840903a502c6366818b05960c2437d8c630bdd01ae2b2857e80c7004c02d819b00d6004c02d8063015a05cc10e8252815b091c295826b0526206a031c06b0026016c01490d300c64204048c2910c39018e031806a805311d43248029201e0ef469282dc80d7004c02d8733001601ac161860d01ba024430b8399004a0c3a048c0b1068e425c50680dd03161e44169875080d7004c1618bc708ed018e060861c80b70064005c0130f960ec4009805b1c1207743e5864d034e309c364878300c602c461a8133212a02fc04c89ab11e204cc0058219066a246202dc0130f96193c2a381dd20b2309c7048c350f0615942bf806319a1015e236840280a308cc139401982622b62009c0510eae014428a86030032004c02d8bdb0766171c3be80ad00d6253c02b87c706e21ae41db901f173901ae028801300b60ecc0568019007e2f6c2e3814f0a2a180c04880f900d6054472d84850d5a0f745ae870d01960edc5ce8c4d0fce1e641b540918c0a0aaa042c33d02cd016e028805b01070cdc56b401380322f6c00c8083007e016402885150c060b9c00986b102f21b5c3f38379129a108402bc0911091004e0288083002614541d983370032) (ReplayFast.packedGroup 6 0x1f2c11c86f7006600fc0f78191025a147410281f4801f00240068769041208e40868430801b0024006800f0026009480f80150dda007e1108a32802b003400482cd0026407c52883a705d50036004800d20ba1da4166904d022a0df4364803f0027002400780250581003600480130202000400680150c0605e40138036802b002400f80250042005400680f304622f043598a0d14de0a645cd400d8012000400f801500260084092821f04720b34092835d0d360004012800d10f60b02006c001024a3b24080800c802b004c004801f048208e40108025002a00c40888121190e0ef4306816d0012007c11c8013004200d400a8001055e180c080859d006f1b5c3f38799055a0cf45ac40318002087a00ac0090042004c00f8239048200d40008101004a0b3401881110242321c1de860d002a055433d8ce2802b00544d8816d151e02ac537859d180e2f0431c870a80630b34673853521ea00c201ac64f059a04942a58d6506b900361e183cb0c7e0032018c17f1339009e19e8a46804b08f43b440218012004c3648021059a0d8c1d6876880431b241668873209a0d7411c8768803f1da40044013a09a0022007c0010011002e34e807e801302c4004805b028500260108009007e0094007800b003e1944009814f04560024013802117b5009e7e7823f15e61b3c01883d10e322ddc111402580422f6c00780130016007c5798b5d0d5a008400490490ca2053c11585a90d9e3f3c11f80e90746054443e82d5076e0ae4312866308fa396c2a98fa309ea08c40a78213216a062c0808025004e00d430180e701a100d65f68bf517ba28c429f8bf0804f09e45c44025804a11ac2b787bd0f821d843cc86d509420bec04980f71186180c337402582fa406c81a8082803f00840058651004a181401385ed0042002c004800f0026161c056823f17b6053c367803107a22ddc00f40318e8600dc2fe849506ce058c89d4027804a003c00480130042002c3c58bdb0b4a0edc30285b320921b3c18685c705fe040408d8027161e0f2400b83d101e60d14021855300622e2459e8bf5175e2b1c31d836080632a0c2b787bd0f32128428482db049a2de2013c6510152153c3bb86fa804b002401083188027002c0128af300422d9415c800f0ca200244b880130b0e16a4013847d006209f45ea81a90245009e32885870b5232441434013804a002c328897115e600845b282b9001e03e4009853904ba00dc3448056804b002c0108b65001e1944004803f0c1a161c01280ad0bda08fc87a802708fa00c401a827d0a722f5401b83d1035500d600580090ca2003c0108b65007e00942f6823f004e02b430685870a9a408c1bd8117006e0f445468035069e41a452b80c6806b02dc83a403180e20d041a24027918a0adc241402580420024005803f0c1a161c00785a518ca009400b847d068a09f45ea81a91c7e048a012c6510a9e19e429c88591849008600790550285007e2498878801f007c5ed864d004e007c005800900422bcc01a8031008e0134007865100f20f3401f8acf044e11ac012847d0bea3ea2023c6510a9e35940a8403595e6094c029403198ee008600483190d921b743e580310be2009c00f800b0ca2002427a852d006a0b1469980a119520d645c38021075500d60058009004e14b43e586c90062007c32885990b4a095419f82c50182027c3bb8b6d031900c60048319004e002c00486c900621b7402386c902ae0c4468381850546289a018c7cb0d92009c00f800b0ca2169412a878b06260f8482c87cb08fa194412a88b90069009e4c3801f803e002c328800900621b342c380270a62167402c805d00be238c2d487f7047e0f243dd83a302c631fc1408193060e02e202fc009003e002c01f865100be1e2c0b185ec80bf002400f800b007e00c401385310b3a016402e847d0d9a0c34140819302360e6418287731bb606aa02ec0a52002021c0c940598016002400f802700b200fc1d982e880b301942ce8531014e01ec1408766804f00c42c38009003e002c01f854d019e009c08f80af07b224840b78b052276203447784a30159009e004801f001600fc039853700be157c013847d05d23f041a08070804f153481f80268063002400f800b007e183457980310a62016402e847d04a6014c3c5803f0c1a017407c819880bb1a2407f80f080b31674298803f01f21834328897105021d9c02bc47d033100c601f860d15e603e4328854d18ce02443dc80370a6e044c0a3829d0971007e0058651001219343e58c7720b217c427a8b77051a007c42b8031005300845c58bcf17de2ec45fb8cad079a015a010c02900422e645ff8bd708d632ba010c6b3004211c402c863b08de0ee444687d50f3207ca02cc12716fd008604d8b8f00422dfa014cba517522dec5df85550135007e82c8533014601ec014801e8063194c054854f08a9007e1c98778801302c400487cb17b5003e66c8aba8013003c16b800b15e602c4004801f16ca0b44306401f8d9e0b5c57982370ca2181c12a8613062e0c4c142815307190026005800f05ae08dc01880b100121b34127822f188e0c5c189828502960e32004c00f00162bcc30686c90dba002c0078af30c1a1b2405682d70b1a00c400f80b100b238fc2518ac307be019c1b9807b0012018a02cc00b001e2bcc05682d7046e)))) (q (q (ReplayFast.packedGroup 6 0x63c01780dd149207f400e810f058622143db8ce8808b1554586402fa0b200bc1cc40438b121bac1a3812b06fd01060008940807f000c137403d81062b5201cc081098d00de613852f1c12160c2be81391fe623cc00e81ff02b900d62a282470cbe236c7f98138805b04ec3c58a0e802300446f682611e9d006e1948940803342d480c400f801e000400c401380062c72002c013063e006c0028013065224da00dc013000a006c192800112b1006e1948013800a000c00d8013005a0cec574402d8026000c002801b00020cd453c4013804e0004009402580060cd454040138026006c0028003004a1b6c37082c90e761a7427a8035006e00a401c820b005a43d42d640398006004c0138025003600dc01486e1000a0b2439d86db0d3a00d4820800307323dec0bb85ff1af100de36d869d0d36001416486e10c922a4a01ac005000611f420888b702b617fc07588c8804b009400d402d805a17fc01a8eb702ca3a4201ac16902ea39f2016cee102d23c72014c46b0079004e00d800500260092013c00315de0cec00dc00312950016001800512960c9418f800500062504000850c800b0014291801b004b000c05a81d0803700142918001001d001619480050006006c05a81488037000400d40058036001400180010652009419a89ac804b000c248801b00020ca40129041000a04cc19a8a7b14ea17ec1e683471d450096082810314e5006e194800980060cec57740058012003c00280e10a92002400780050dc21b6c6b2801b01161a6c2bc80c70f9a193c1d7401b83b60e8406d8028801315241cc86c117c200246228201018e395406c81df14563ef400084d3003611a2004c39917c2000c0708737018e197465e81f9110a1202002c6db0d36000c00280090716197451d80c50721002600286db0d42148c01283850011009600181fa800b1b6c3508523000a0d5c0d680098aca3112002c399005a1b6c3708491004e148c1a38003001200944aa8004804b148c24886e109ea1b6c0138347005a0092002c0d5000a3e0c1f68de8804b0e640018c45119201dc2a9810111962d0c4748487004a127c234402da1f601d2009c6db0dc21a743638c690a65002e0168035007200b40098035006e00fc0058041023a0454007895502fe219c0ac404186ea01046e9826702f63cac4aa90d9032639943c881bf1dfd010612d82f304c22b6c6e087131bbe0d2c6cd879102fe064c4a14035807e004c0168034807f44b4009802d006e0e5c01ccf1504c236b201bcf4d04c237aa005c0130f8a40648288cfb01de209c14d80c10582002c0d9403583060c0c577401394720e2c00990190067209c011401394722f6c009803190ce13c403e801d009200be2da818e802733840c98012805b00b419187e51fae0942016d00d04ad004e0bf85f3002500ae001802b005a2bf2015c02b16a900b6000831f155d00ae1928afc805311140c0888a804f1b143658534804b13e446c4023859e0512010c03b008235da00fc31f065224d200dc4af15a1005e17a8a84802b1f845694013925e0c94498401184c609b46e4400f80062e8a006c00312dd002e01f86490c161c4c7f88a3d13f641b43a782b507920c744d140099f2a3112003c0c1058900161ff83e51bc9000e004808f0186001c3768005071a000400480070dee02240458003001a41540ed800a801b00240068012800700240618007011e1bdc05e80890056006c046808b0aca003c0018be106d215fc09b870321ee09ec27886331059000e0048007017a006c27880c30aca023c045828f0006227a006c009000e023c05e801b001a13c4649400f8012001c353869b0056311c009800d801200b43268252800f002400380150002001e0038009001e1f2c006400f8012001c60a400d83460252005c009003602f4278819b001600ac09b830c801700340044007800e19340108008800f002c00480c3017a2474003814f20aa066c5e283dd001a33dc0074007801230840458ccf0112006c046802d003e0ae43e58243000e2f8460b8017115a226443088f9106e211c04b827704663972003c009018602f448e801b005a0ae412180070f96022c667803f00d209d444c8861119e20dc45f8051108d001e3e58009018602f400d8611002e159427880070021007e004800b003e3824010c2751205007e004801f0186158c6108665005e00e405e891d004623d4035860d14f9007e004800b184202f40458ccf114e008c047808918ee416456184f5090604fc32882ed0b4a112c014400d81860d92005c0090016003400acc33057d002e006800906621b24652800d00120cc43e58c21018602f400d8665123a058402288950016309c1b9848308e2005432b881d066a2b4a00acf6d04c2384a005c00d00120cc405e80c3123a313c172812900163fdc1c6400d801200343268001002500360008009001a004e0098341066e202a009c821066a2182007c02f06fe396a006c00f001202f400d80c3123a022c6678c21011200ac01687cb18ee41641ea8135027e1944695859b03ae002400682fd0731003e00480c3017a24746278771001b02f400d8161011200ac045812f03c90026004800f001a1bb401280010026007c80f400d801e0034004858708621da2007c00d001214f40048025001a413400786ed00021da402a807b0582) (q (ReplayFast.packedGroup 5 0x380a007c013001e003200ec01d004a003e000801f001d009600e800d00250076001802f004a007401a8a80803b00740134025800600944a5801d00110096001802509ea00a428584f910ce2c02014c02509ea000c01584ff10ce2bea00ec02f0c02000c69d8001003629ec00e84f5128241540148a7514e60f340188cbb14e100d6618812511a900c600180250a0a2a02012d0551a76000c581800315fe00940018b14804b000c58884710f461554012402f865e000c017831f15dd00be18f833505be000c00a894a805314b400d4015802a006c017801f807e005400d8012802b00b4297802920aa17c427a802500620c7c5648abd063e34ec56686c30aaa122c12583cd003e416c20387a90ab6170c2e086550b0a0052018c029005a182c29784f520aa00940018b1100062c0c69d85550916000c01884710ade1efc318905b162900c60018b1a8053000c0148527007e1c8c0148527007e2b62014c029005b00bc001802d150100be18f832b15b100b619b8b1c80530094001852f117200b40148467063e41ba014c02f04c6096c0148f46805f3dd4134826d1e5a058c6ea402da082000c12b402982c602ca012c003161a009418f8ac4804b00041928b62803f15547ea848b0d7e0f3427f84c8803b0ca4012401b8dc2182c000801d20b22a0400e801b128200b401786dd0d4240344339059157a092c00f80291591007e1e684ff00962b4c02182071eb9006e017801b201a219c82c815f003e057c09e83cd0a0e0d1c76d8f8f1d4100b60008ad7003b0c7c00e887520b22c6a00ec31f003a1b7434f900d0dc2219c82c8b030b4a2884018802d09f2141c57f8035129500b6017886720b22c0c1e682df0dba1a7479c80250466252c0168a24806300bc433905916061b841e6900d003a28842d2866d0dba1a6c588847109fe3ce47d282330062289200ec31f10ce416458182df005e1b74350869f201a0f3401b802512960074588847100962c6402182070aae3d747d28261216e37fa01bc4ff09f22c444528afe803b1b7434e886720b2007401b81390df2058c2d7403188fa10fc802402990ce4164014402f805e403482c831f162900be000900d159900a600e813910ce4164017401d8dba1a7443390591efa1604507878b216e16ba00dc01d0dba1a8408082eb00520c7c00d402f87320d0c018402990ce41641cc8a0f01ba00c200ec6e10c161b74350810105d6416454086b510ce2c0c34f8b1b003a2724084836f15fe1b8c38e84b716222be401480ed076e011431d8435038e15ca00ec6dd0d420404175905915021a7c4bd801d020e2bfa00ec6dd0d42219c82c8399135e) (ReplayFast.packedGroup 4 0x1b6c017800500463dac07086a118221fe439b40238ace3c5c2b590131ee9001600289c300022b2200fc007000200b200bc1e103f2332c0df8f00800f004c0018007071e00640368b3300260b0414d800906560c9401780030022005c54d80231571005e00c806d0022002413680170026001c1608c1516660ca4192802f004e2a7200cc009064a00bc0068a9d001a007c6eb800900060064012800d003e375c004832b0006060c3ee8a4920a23bc41c58ab91e9d0096006801f1bae0024195832900063c0401281831e2e414474b838b037a3d3c4aa8ab906ea061c07e86de804b003400f8dd70012000c00cc017071628e400c401f802600bc00f8025003e0004004832b00260c943008b6e803f007c0098009064a18045b840278536000c11a823b004625547788ca10fad0096300803c803f004c0179041000217da00ec38b147200ca009c009065600341928b73001e003400483250006410c3058ef104ae0d1c5b581eb16bd003e006800906520c944b0400d80120ca401780410017000400a4009801e000c00980010012252c0068b9f184e2854297803516061a8457f84f900160baa009c003005e2a02007c003005e2a04007801d000600040048b1b1296410c58a85fb0c92182c36d8ef104ae01e434e8b03116e0f347b082610f16))) (q (ReplayFast.packedGroup 3 0xbc6bb8021038e00446ce81e306ed0046002826304c238446d8800905ee363c124806106520c940018a4901ea1f743c2819501660ac426d81e9048a00e2003c009000a0bdc179825b04c6004c1958329005e000c14a8007061e3cd475f818319da3c3c1778941030e006c008816f1d2a397c15481c70d1a26ea008ce951e1e1fac72f80cd038e042c4dd8ef706a6289a003c009064a00bc0068a9d001a000c00e800d00120014179801319da0042002c0050732001a002c007003201b4599826d002600241948325005e3c5c00f86db000a008c7b580e105860a5401282a31cce00ec00b4025803209b4003801f0006) (q (ReplayFast.packedGroup 2 0x19a4008801504b231d200ac035047a194414f9019177a0bbc098804e8023004462182350fad004611d8ae480170024194802f12820054003c009064a00bc54e4005802600141318009000e0bdc1308003058230d409f82c31caa032406c80e11b1e3584008800b0dfd0046002826104c636c40048329064a) (ReplayFast.packedGroup 1 0xb00020024195832516e60014001800b1a76083a002c00d00120c941958b73001a001c009800d001e001430382c1182a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35323 : (runProg 6 (evenMask 217) (s35323,get4 s35323 0) p35323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h87 h88 h94 h100 h103 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s35323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),Z5049,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1838 36),(R (R Z5868 u63 63) u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 (R u20 Z2685 20) 36),Z6866,(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R Z5326 u63 63) u127 127),Z1047,Z1047⟩,⟨(R (R Z2079 u100 100) u103 103),Z6200,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u88 Z2917 88),Z7055,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨Z440,(R (R Z4730 u63 63) u127 127),Z440,Z440⟩,⟨Z1360,Z5474,Z1360,Z1360⟩,⟨Z2248,Z6572,Z2248,Z2248⟩,⟨Z3320,Z7330,Z3320,Z3320⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4875 u63 63) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1579 u63 63),(R Z5728 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6755,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3653,Z7683,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5215,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1921 u103 103) u109 109),Z5976,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z2744,Z6884,Z2744,Z2744⟩⟩,⟨⟨Z288,(R (R Z4466 u63 63) u127 127),Z288,Z288⟩,⟨Z1108,(R Z5365 u109 109),Z1108,Z1108⟩,⟨(R Z2162 u46 46),Z6272,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2957 121),Z7154,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z480,Z4774,Z480,Z480⟩,⟨(R u28 Z1397 28),Z5517,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2272,Z6640,Z2272,Z2272⟩,⟨Z3386,(R Z7488 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z615,Z4923,Z615,Z615⟩,⟨(R u1 Z1672 1),Z5758,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2598 114),(R Z6779 u80 80),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3715,Z7821,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 Z910 114),Z5264,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1962,(R Z6043 u80 80),Z1962,Z1962⟩,⟨(R u126 Z2800 126),Z6911,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4588 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 (R (R Z1230 u84 84) u87 87) 88),(R Z5394 u109 109),(R u88 (R (R Z1230 u84 84) u87 87) 88),(R u88 (R (R Z1230 u84 84) u87 87) 88)⟩,⟨Z2200,(R Z6340 u80 80),Z2200,Z2200⟩,⟨(R u57 Z3033 57),Z7215,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z515,(R (R Z4798 u63 63) u127 127),Z515,Z515⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5577,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R Z2318 u46 46),Z6692,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3449,Z7560,Z3449,Z3449⟩⟩,⟨⟨Z655,Z4955,Z655,Z655⟩,⟨(R u114 Z1755 114),(R (R Z5788 u63 63) u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2637,Z6802,Z2637,Z2637⟩,⟨Z3761,Z7843,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4308,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 (R u20 Z978 20) 28),(R (R Z5297 u63 63) u127 127),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u7 Z1993 7),Z6116,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,Z6963,Z2852,Z2852⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4654,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u28 Z1300 28),Z5426,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2228,Z6424,Z2228,Z2228⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7283,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z547,(R (R Z4837 u63 63) u127 127),Z547,Z547⟩,⟨(R u62 Z1507 62),(R Z5630 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6729,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3564,Z7616,Z3564,Z3564⟩⟩,⟨⟨Z705,Z5009,Z705,Z705⟩,⟨(R u36 Z1822 36),(R Z5828 u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2658,Z6827,Z2658,Z2658⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3986,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z774,(R (R Z5053 u63 63) u127 127),Z774,Z774⟩,⟨Z1873,(R (R Z5872 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2697,Z6870,Z2697,Z2697⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4382,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,Z5338,Z1067,Z1067⟩,⟨(R u57 Z2089 57),Z6216,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2933 57),(R Z7068 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z459,Z4737,Z459,Z459⟩,⟨Z1384,(R Z5485 u109 109),Z1384,Z1384⟩,⟨Z2252,Z6588,Z2252,Z2252⟩,⟨Z3328,Z7376,Z3328,Z3328⟩⟩,⟨⟨Z587,Z4885,Z587,Z587⟩,⟨(R Z1600 u87 87),Z5736,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6759,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3666,Z7798,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4068,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5231,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z6000,Z1925,Z1925⟩,⟨Z2764,Z6888,Z2764,Z2764⟩⟩,⟨⟨Z293,Z4540,Z293,Z293⟩,⟨(R Z1127 u94 94),Z5371,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z6284,Z2171,Z2171⟩,⟨(R u121 Z2961 121),Z7167,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,Z4781,Z484,Z484⟩,⟨(R u28 (R u20 Z1402 20) 28),(R (R Z5541 u63 63) u127 127),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2280,Z6656,Z2280,Z2280⟩,⟨Z3415,Z7496,Z3415,Z3415⟩⟩,⟨⟨Z623,Z4935,Z623,Z623⟩,⟨(R u65 Z1695 65),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6786 u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3721,Z7825,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4250 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z922 20),Z5268,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1971,Z6056,Z1971,Z1971⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6919,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5402 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6356,Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z7223,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z523,Z4811,Z523,Z523⟩,⟨Z1459,(R (R Z5585 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u126 Z2390 126),Z6708,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7574,Z3471,Z3471⟩⟩,⟨⟨Z664,(R (R Z4965 u63 63) u127 127),Z664,Z664⟩,⟨(R Z1760 u100 100),Z5798,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,Z6809,Z2643,Z2643⟩,⟨Z3789,Z7848,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4316,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z5309 u63 63) u127 127),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2030,Z6140,Z2030,Z2030⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6976,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4672 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5436,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2236,Z6440,Z2236,Z2236⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7294 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4856,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1515 62),Z5645,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2461,(R Z6733 u80 80),Z2461,Z2461⟩,⟨Z3589,Z7624,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z5013 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1826 36),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2662,Z6851,Z2662,Z2662⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,Z5197,Z782,Z782⟩,⟨Z1885,Z5930,Z1885,Z1885⟩,⟨Z2722,Z6876,Z2722,Z2722⟩⟩,⟨⟨Z247,Z4405,Z247,Z247⟩,⟨Z1074,Z5343,Z1074,Z1074⟩,⟨(R u121 Z2119 121),Z6232,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z7077 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z469,Z4746,Z469,Z469⟩,⟨(R Z1388 u92 92),(R (R Z5493 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2257 36),Z6604,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3341,(R Z7415 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4897 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5747,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z6763,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,Z7804,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5240,Z864,Z864⟩,⟨(R Z1945 u46 46),Z6016,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2770,Z6894,Z2770,Z2770⟩⟩,⟨⟨Z297,(R (R Z4552 u63 63) u127 127),Z297,Z297⟩,⟨(R u7 Z1146 7),Z5379,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,(R Z6300 u80 80),Z2180,Z2180⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7189 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z488,Z4786,Z488,Z488⟩,⟨(R u28 Z1406 28),Z5552,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2289 u100 100),Z6672,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3427,Z7500,Z3427,Z3427⟩⟩,⟨⟨Z646,Z4939,Z646,Z646⟩,⟨(R u65 Z1703 65),(R (R Z5773 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6791 u80 80),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3738,Z7830,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4272,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5277 u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6928,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4618 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5413,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6380,Z2219,Z2219⟩,⟨(R Z3069 u127 127),Z7263,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z535,Z4822,Z535,Z535⟩,⟨Z1485,(R (R Z5607 u63 63) u127 127),Z1485,Z1485⟩,⟨(R Z2396 u109 109),Z6715,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3503,Z7605,Z3503,Z3503⟩⟩,⟨⟨Z685,Z4976,Z685,Z685⟩,⟨Z1805,(R (R Z5810 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2647,Z6813,Z2647,Z2647⟩,Z3824⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4330,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨Z1023,Z5316,Z1023,Z1023⟩,⟨(R u36 Z2047 36),Z6152,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2900 u24 24) u64 64),Z7026,(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5454,Z1341,Z1341⟩,⟨Z2240,Z6464,Z2240,Z2240⟩,⟨(R u62 Z3192 62),(R Z7303 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u28 Z556 28),Z4861,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1520 62),(R (R Z5651 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6743,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3611,Z7628,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z722 7),(R Z5021 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1830 36),Z5848,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2666,Z6857,Z2666,Z2666⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5206,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,Z5960,Z1895,Z1895⟩,⟨Z2732,Z6880,Z2732,Z2732⟩⟩,⟨⟨Z268,Z4416,Z268,Z268⟩,⟨(R Z1102 u24 24),Z5349,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2136,Z6248,Z2136,Z2136⟩,⟨(R u57 Z2948 57),Z7145,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z476,(R (R Z4750 u63 63) u127 127),Z476,Z476⟩,⟨(R Z1392 u92 92),(R (R Z5505 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2261,Z6620,Z2261,Z2261⟩,⟨Z3376,(R Z7461 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z603,Z4901,Z603,Z603⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5751 u63 63) u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2589 114),Z6772,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3708,Z7813,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4118 u63 63) u127 127),Z35,Z35⟩,⟨(R u114 Z899 114),Z5258,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1954,Z6032,Z1954,Z1954⟩,⟨(R u62 Z2781 62),Z6898,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4564,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u88 Z1223 88),Z5383,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2187 u122 122),(R Z6324 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3020 57),(R Z7198 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z492,Z4794,Z492,Z492⟩,⟨(R u28 Z1410 28),(R Z5564 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2294 u100 100),Z6683,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3443,Z7548,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u109 109),Z4949,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u36 Z1723 36),Z5784,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2623,Z6798,Z2623,Z2623⟩,⟨Z3757,Z7834,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4288,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u87 87),(R Z5290 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1986 7),Z6100,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2828,(R Z6939 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4636 u109 109),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u121 Z1277 121),(R (R Z5417 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z6400,Z2223,Z2223⟩,⟨Z3105,Z7273,Z3105,Z3105⟩⟩,⟨⟨Z543,Z4831,Z543,Z543⟩,⟨(R Z1497 u94 94),(R (R Z5616 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2425 u63 63),Z6723,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3519,Z7612,Z3519,Z3519⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4990 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1817 u103 103),(R (R Z5816 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2652,Z6817,Z2652,Z2652⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4350,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1034,Z5320,Z1034,Z1034⟩,⟨Z2072,(R Z6176 u80 80),Z2072,Z2072⟩,⟨Z2910,Z7040,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z428 65),Z4716,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R (R Z5463 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u36 Z2244 36),Z6480,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u126 Z3207 126),Z7324,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4867 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1558,Z5715,Z1558,Z1558⟩,⟨Z2485,Z6748,Z2485,Z2485⟩,⟨Z3644,Z7661,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),(R Z5034 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1834 36),(R (R Z5852 u63 63) u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2674 36),Z6861,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3918,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z754 u80 80),(R (R Z5050 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1839 36),Z5869,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u36 (R u20 Z2686 20) 36),Z6867,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5327,Z1049,Z1049⟩,⟨(R (R Z2081 u100 100) u103 103),Z6204,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u88 Z2920 88),Z7060,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z452,(R (R Z4732 u63 63) u127 127),Z452,Z452⟩,⟨Z1378,(R (R Z5480 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2249,Z6576,Z2249,Z2249⟩,⟨Z3321,Z7335,Z3321,Z3321⟩⟩,⟨⟨Z574,(R Z4880 u109 109),Z574,Z574⟩,⟨Z1580,(R Z5730 u109 109),Z1580,Z1580⟩,⟨(R (R Z2506 u80 80) u128 128),Z6756,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3656,Z7777,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4046 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),Z5218,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u109 109),Z5980,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2757,Z6885,Z2757,Z2757⟩⟩,⟨⟨Z290,(R Z4524 u109 109),Z290,Z290⟩,⟨(R u88 Z1114 88),Z5366,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2164,Z6276,Z2164,Z2164⟩,⟨(R u121 Z2958 121),Z7156,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z481,Z4775,Z481,Z481⟩,⟨(R u28 Z1398 28),(R (R Z5520 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2274,Z6644,Z2274,Z2274⟩,⟨Z3388,Z7489,Z3388,Z3388⟩⟩,⟨⟨Z618,Z4928,Z618,Z618⟩,⟨(R u65 Z1689 65),Z5759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2599 114),(R Z6780 u80 80),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3716,Z7822,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z911 u84 84),Z5265,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1963,(R Z6044 u80 80),Z1963,Z1963⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6912,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4592 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),(R Z5395 u109 109),(R u88 (R (R Z1231 u84 84) u87 87) 88),(R u88 (R (R Z1231 u84 84) u87 87) 88)⟩,⟨Z2204,(R Z6344 u80 80),Z2204,Z2204⟩,⟨(R u57 Z3034 57),Z7219,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z518,Z4800,Z518,Z518⟩,⟨(R u28 Z1417 28),(R (R Z5580 u63 63) u127 127),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R Z2320 u46 46),Z6695,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3456,Z7561,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4958 u109 109),Z657,Z657⟩,⟨Z1756,(R Z5792 u109 109),Z1756,Z1756⟩,⟨Z2638,Z6803,Z2638,Z2638⟩,⟨Z3762,Z7844,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4310 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R Z5306 u63 63) u127 127),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u7 Z1995 7),Z6120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6966,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z387,Z4662,Z387,Z387⟩,⟨(R u28 Z1302 28),Z5427,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z6428,Z2233,Z2233⟩,⟨Z3124,Z7284,Z3124,Z3124⟩⟩,⟨⟨Z548,Z4850,Z548,Z548⟩,⟨(R u62 Z1509 62),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6730,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3570,Z7621,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),Z5010,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1823 36),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2659,Z6828,Z2659,Z2659⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3988,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z777,(R (R Z5055 u63 63) u127 127),Z777,Z777⟩,⟨Z1876,Z5874,Z1876,Z1876⟩,⟨(R u114 Z2703 114),Z6872,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4392 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u87 87),(R (R Z5339 u63 63) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2095 57),Z6220,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2935 57),(R Z7069 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z461,Z4740,Z461,Z461⟩,⟨Z1385,(R Z5486 u109 109),Z1385,Z1385⟩,⟨(R u36 Z2253 36),Z6592,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3333,Z7396,Z3333,Z3333⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4886,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5737 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6760,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3670,Z7799,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4082,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z5232,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6004,Z1928,Z1928⟩,⟨Z2766,Z6889,Z2766,Z2766⟩⟩,⟨⟨Z294,Z4546,Z294,Z294⟩,⟨(R u7 Z1141 7),(R (R Z5372 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z6288,Z2173,Z2173⟩,⟨(R u121 Z2962 121),Z7168,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z485,Z4782,Z485,Z485⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5547,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2281,Z6660,Z2281,Z2281⟩,⟨Z3422,Z7497,Z3422,Z3422⟩⟩,⟨⟨Z625,(R (R Z4936 u63 63) u127 127),Z625,Z625⟩,⟨(R u65 Z1698 65),Z5770,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6788 u80 80),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3733,Z7826,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4252 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z926 20),Z5273,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1972,Z6068,Z1972,Z1972⟩,⟨(R u126 Z2812 126),Z6920,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4602,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5410,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6368,Z2212,Z2212⟩,⟨(R u121 Z3058 121),Z7225,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z525,(R (R Z4812 u63 63) u127 127),Z525,Z525⟩,⟨Z1461,(R (R Z5586 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z6712,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,Z7576,Z3472,Z3472⟩⟩,⟨⟨(R Z675 u46 46),Z4966,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1765,Z5799,Z1765,Z1765⟩,⟨Z2644,Z6810,Z2644,Z2644⟩,⟨Z3801,Z7849,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4320,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z986 20),Z5310,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u36 Z2041 36),Z6144,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7011,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4696,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5440,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2237,Z6444,Z2237,Z2237⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7299 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z553,Z4857,Z553,Z553⟩,⟨(R u62 Z1516 62),(R (R Z5646 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2463,Z6735,Z2463,Z2463⟩,⟨Z3606,Z7625,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z716 7),Z5018,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1827 36),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2663,Z6852,Z2663,Z2663⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4010,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,(R Z5200 u109 109),Z783,Z783⟩,⟨Z1888,Z5934,Z1888,Z1888⟩,⟨Z2723,Z6877,Z2723,Z2723⟩⟩,⟨⟨Z259,Z4406,Z259,Z259⟩,⟨(R Z1075 u87 87),(R Z5344 u109 109),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2123 121),(R Z6236 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),(R Z7078 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z470,Z4747,Z470,Z470⟩,⟨(R Z1389 u92 92),Z5499,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2258,Z6608,Z2258,Z2258⟩,⟨Z3372,(R Z7418 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4898,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1606,Z5748,Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6764 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7808,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z875 20),Z5243,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1948 u46 46),Z6020,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2771,Z6895,Z2771,Z2771⟩⟩,⟨⟨Z298,Z4554,Z298,Z298⟩,⟨(R u7 Z1148 7),Z5380,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u122 122),(R Z6304 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7193 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z489,Z4789,Z489,Z489⟩,⟨(R u28 Z1407 28),(R (R Z5558 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2290 u100 100),Z6676,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3428,Z7508,Z3428,Z3428⟩⟩,⟨⟨(R Z647 u109 109),Z4941,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1704 65),Z5781,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6792 u80 80),Z2613,Z2613⟩,⟨Z3739,Z7831,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5283,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1976,Z6084,Z1976,Z1976⟩,⟨(R u126 Z2818 126),(R Z6932 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4619 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R (R Z5414 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6384,Z2220,Z2220⟩,⟨Z3071,Z7265,Z3071,Z3071⟩⟩,⟨⟨Z538,Z4824,Z538,Z538⟩,⟨Z1487,Z5608,Z1487,Z1487⟩,⟨Z2401,(R Z6716 u80 80),Z2401,Z2401⟩,⟨Z3505,Z7606,Z3505,Z3505⟩⟩,⟨⟨Z687,Z4977,Z687,Z687⟩,⟨(R (R Z1813 u100 100) u103 103),Z5812,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2648,Z6814,Z2648,Z2648⟩,Z3826⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4334,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨Z1025,Z5317,Z1025,Z1025⟩,⟨Z2054,Z6160,Z2054,Z2054⟩,⟨(R (R Z2902 u24 24) u64 64),Z7030,(R (R Z2902 u24 24) u64 64),(R (R Z2902 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4706 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),Z5457,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2241,Z6468,Z2241,Z2241⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),(R Z7306 u80 80),(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z557,Z4864,Z557,Z557⟩,⟨Z1553,(R (R Z5652 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),Z6744,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3613,Z7629,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5028 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1831 36),(R (R Z5849 u63 63) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2671,Z6858,Z2671,Z2671⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4030,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z5207 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5964,Z1897,Z1897⟩,⟨Z2735,Z6881,Z2735,Z2735⟩⟩,⟨⟨Z269,(R (R Z4418 u63 63) u127 127),Z269,Z269⟩,⟨(R u88 Z1103 88),Z5350,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2157 u46 46),Z6260,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2954 121),Z7146,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z477,Z4768,Z477,Z477⟩,⟨Z1393,(R (R Z5507 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u36 Z2262 36),Z6628,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3382,(R Z7463 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z605,(R (R Z4902 u63 63) u127 127),Z605,Z605⟩,⟨Z1659,(R (R Z5752 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u114 Z2590 114),Z6775,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3710,Z7815,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4120 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R Z5260 u109 109),Z907,Z907⟩,⟨Z1955,Z6036,Z1955,Z1955⟩,⟨(R u62 Z2786 62),Z6899,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4578,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1224 88),Z5388,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2188 u122 122),(R Z6328 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3021 57),(R Z7199 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,Z4795,Z493,Z493⟩,⟨(R u28 (R u20 Z1411 20) 28),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2308,Z6684,Z2308,Z2308⟩,⟨Z3445,Z7551,Z3445,Z3445⟩⟩,⟨⟨Z652,Z4950,Z652,Z652⟩,⟨Z1743,(R (R Z5785 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2632,Z6799,Z2632,Z2632⟩,⟨Z3758,Z7835,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z87,Z4300,Z87,Z87⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u7 Z1987 7),Z6104,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,(R Z6942 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z364 71),(R Z4642 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z5418,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6404,Z2224,Z2224⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7274,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z544,Z4833,Z544,Z544⟩,⟨(R Z1498 u94 94),(R Z5617 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2427 u63 63),Z6724,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3521,Z7613,Z3521,Z3521⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5005,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1819 36),(R Z5819 u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2655,Z6822,Z2655,Z2655⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4352,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1038,Z5322,Z1038,Z1038⟩,⟨Z2076,Z6180,Z2076,Z2076⟩,⟨(R u88 Z2911 88),Z7046,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4718 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1353,Z5464,Z1353,Z1353⟩,⟨Z2245,Z6484,Z2245,Z2245⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7326,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u28 Z563 28),Z4869,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1574,(R (R Z5716 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2491,(R Z6749 u80 80),Z2491,Z2491⟩,⟨Z3645,Z7662,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1835 36),Z5864,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 (R u20 Z2676 20) 36),Z6863,(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3974,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,Z5051,Z770,Z770⟩,⟨(R u36 Z1844 36),(R (R Z5870 u63 63) u127 127),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u114 Z2693 114),Z6868,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4366 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R Z5332 u109 109),Z1054,Z1054⟩,⟨Z2083,Z6208,Z2083,Z2083⟩,⟨(R u88 Z2923 88),Z7061,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z453,Z4734,Z453,Z453⟩,⟨Z1379,(R Z5481 u109 109),Z1379,Z1379⟩,⟨(R u36 Z2250 36),Z6580,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3322,Z7371,Z3322,Z3322⟩⟩,⟨⟨Z576,(R Z4881 u109 109),Z576,Z576⟩,⟨Z1582,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7780,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z5221 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1923 u103 103) u109 109),Z5984,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨Z2758,(R Z6886 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z291,Z4528,Z291,Z291⟩,⟨(R u88 Z1115 88),Z5369,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2166,Z6280,Z2166,Z2166⟩,⟨(R u121 Z2959 121),Z7158,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z482,(R Z4776 u109 109),Z482,Z482⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5538,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2275,Z6648,Z2275,Z2275⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨Z620,Z4933,Z620,Z620⟩,⟨(R u65 Z1692 65),(R (R Z5760 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2602 114),(R Z6784 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3718,Z7823,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4246,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5266,Z917,Z917⟩,⟨Z1966,Z6048,Z1966,Z1966⟩,⟨(R u126 Z2806 126),(R Z6917 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4594,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 (R (R Z1233 u84 84) u87 87) 88),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u88 (R (R Z1233 u84 84) u87 87) 88),(R u88 (R (R Z1233 u84 84) u87 87) 88)⟩,⟨Z2206,(R Z6348 u80 80),Z2206,Z2206⟩,⟨(R u121 Z3046 121),Z7221,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,Z4802,Z519,Z519⟩,⟨Z1447,Z5582,Z1447,Z1447⟩,⟨(R u126 Z2386 126),Z6700,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,Z7562,Z3469,Z3469⟩⟩,⟨⟨Z658,Z4961,Z658,Z658⟩,⟨(R u114 Z1757 114),(R Z5794 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2640,Z6804,Z2640,Z2640⟩,⟨Z3763,Z7846,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4312 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z980 20),Z5307,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1996 7),Z6124,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6967,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R u1 Z389 1),Z4668,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,(R (R Z5430 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2234,Z6432,Z2234,Z2234⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7288,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u28 Z549 28),Z4852,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1510 62),Z5636,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6731,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3581,Z7622,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5011 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1824 36),(R Z5833 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2660,Z6849,Z2660,Z2660⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3990,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z779,(R (R Z5056 u63 63) u127 127),Z779,Z779⟩,⟨Z1877,Z5902,Z1877,Z1877⟩,⟨(R (R Z2717 u84 84) u100 100),Z6874,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4393,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u87 87),Z5341,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u121 Z2112 121),Z6224,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2936 57),(R Z7074 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z464,Z4742,Z464,Z464⟩,⟨Z1386,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1386,Z1386⟩,⟨Z2254,Z6596,Z2254,Z2254⟩,⟨Z3335,(R Z7398 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z594 u80 80),Z4887,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5743,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6761,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3674,Z7800,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4092 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6008,Z1931,Z1931⟩,⟨Z2767,Z6892,Z2767,Z2767⟩⟩,⟨⟨Z295,Z4548,Z295,Z295⟩,⟨(R u7 Z1143 7),Z5373,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,Z6292,Z2175,Z2175⟩,⟨(R u121 Z2963 121),Z7175,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z486,(R (R Z4783 u63 63) u127 127),Z486,Z486⟩,⟨(R u28 Z1404 28),Z5549,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2284,Z6664,Z2284,Z2284⟩,⟨Z3424,Z7498,Z3424,Z3424⟩⟩,⟨⟨Z628,Z4937,Z628,Z628⟩,⟨(R u65 Z1700 65),Z5771,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6789 u80 80),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3735,Z7827,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4254,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,Z5275,Z943,Z943⟩,⟨Z1973,Z6072,Z1973,Z1973⟩,⟨(R u126 Z2813 126),Z6924,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4610,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R (R Z5411 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2216,Z6372,Z2216,Z2216⟩,⟨(R u121 Z3059 121),Z7226,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z526,Z4816,Z526,Z526⟩,⟨Z1469,Z5604,Z1469,Z1469⟩,⟨(R u126 Z2393 126),Z6713,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3475,Z7601,Z3475,Z3475⟩⟩,⟨⟨(R Z678 u46 46),Z4968,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u36 Z1773 36),Z5800,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2645,Z6811,Z2645,Z2645⟩,⟨Z3806,Z7851,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4326,Z141,Z141⟩,⟨(R u28 (R u20 Z990 20) 28),(R (R Z5311 u63 63) u127 127),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u36 Z2042 36),Z6148,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2878,Z7012,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4698,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5441,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2238,Z6448,Z2238,Z2238⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7300 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4858 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1518 62),(R (R Z5649 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2472,Z6740,Z2472,Z2472⟩,⟨Z3609,Z7626,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1828 36),Z5845,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2664,Z6854,Z2664,Z2664⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4014,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z784,Z5204,Z784,Z784⟩,⟨Z1893,Z5950,Z1893,Z1893⟩,⟨Z2729,Z6878,Z2729,Z2729⟩⟩,⟨⟨Z263,Z4408,Z263,Z263⟩,⟨Z1076,Z5345,Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6240,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2943 57),Z7093,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z472,Z4748,Z472,Z472⟩,⟨(R Z1390 u92 92),(R (R Z5502 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2259 36),Z6612,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3373,(R Z7419 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4899,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1609,(R (R Z5749 u63 63) u127 127),Z1609,Z1609⟩,⟨(R u121 Z2550 121),Z6765,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,Z7809,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z5245,Z895,Z895⟩,⟨(R Z1950 u46 46),Z6024,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2774 62),Z6896,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4556,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u122 122),(R Z6316 u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7194 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z490,Z4790,Z490,Z490⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5559 u109 109),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R Z2292 u100 100),Z6680,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3430,Z7537,Z3430,Z3430⟩⟩,⟨⟨(R Z649 u109 109),Z4943,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1706,(R (R Z5782 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2619,Z6793,Z2619,Z2619⟩,⟨Z3754,Z7832,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4284 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R Z5284 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),Z6092,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,(R Z6933 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R Z4624 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z5415,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2221,Z6392,Z2221,Z2221⟩,⟨(R u28 Z3091 28),Z7266,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z540,(R (R Z4825 u63 63) u127 127),Z540,Z540⟩,⟨(R Z1495 u94 94),Z5610,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2402,Z6717,Z2402,Z2402⟩,⟨Z3509,Z7607,Z3509,Z3509⟩⟩,⟨⟨Z696,(R (R Z4978 u63 63) u127 127),Z696,Z696⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5813 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2649,Z6815,Z2649,Z2649⟩,Z3827⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4340 u109 109),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1027,Z5318,Z1027,Z1027⟩,⟨Z2070,Z6168,Z2070,Z2070⟩,⟨(R (R Z2904 u24 24) u64 64),Z7032,(R (R Z2904 u24 24) u64 64),(R (R Z2904 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4708 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),Z5460,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,Z6472,Z2242,Z2242⟩,⟨(R u126 Z3197 126),Z7317,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u28 Z558 28),Z4865,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1554,Z5713,Z1554,Z1554⟩,⟨(R (R Z2480 u46 46) u64 64),Z6745,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3620,Z7630,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R Z5031 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1832 36),Z5850,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2672 36),Z6859,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5211,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,Z5968,Z1903,Z1903⟩,⟨Z2738,Z6882,Z2738,Z2738⟩⟩,⟨⟨Z270,(R (R Z4420 u63 63) u127 127),Z270,Z270⟩,⟨(R u88 Z1105 88),(R (R Z5351 u63 63) u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2159 u46 46),Z6264,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z478,Z4769,Z478,Z478⟩,⟨(R u28 Z1395 28),(R (R Z5508 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2269,Z6632,Z2269,Z2269⟩,⟨Z3384,(R Z7479 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z606,(R (R Z4903 u63 63) u127 127),Z606,Z606⟩,⟨(R u1 Z1663 1),Z5754,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2592 114),Z6777,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3712,Z7818,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4200,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z908 114),Z5261,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1957,Z6040,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z6900,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4582,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u88 Z1228 88),(R (R Z5389 u63 63) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2189,(R Z6332 u80 80),Z2189,Z2189⟩,⟨(R u57 Z3022 57),(R Z7201 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,Z4796,Z503,Z503⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5570,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2310,Z6688,Z2310,Z2310⟩,⟨Z3446,Z7557,Z3446,Z3446⟩⟩,⟨⟨Z653,(R (R Z4951 u63 63) u127 127),Z653,Z653⟩,⟨(R u114 Z1744 114),Z5786,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2634,Z6800,Z2634,Z2634⟩,⟨Z3759,Z7836,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4304,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z973 20),Z5294,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),Z6108,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2838,Z6947,Z2838,Z2838⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u121 Z1280 121),Z5420,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6416,Z2225,Z2225⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7275,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z545,Z4835,Z545,Z545⟩,⟨Z1499,Z5623,Z1499,Z1499⟩,⟨Z2434,Z6725,Z2434,Z2434⟩,⟨Z3522,Z7614,Z3522,Z3522⟩⟩,⟨⟨(R Z703 u94 94),Z5007,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1820 36),(R Z5821 u109 109),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2656,Z6824,Z2656,Z2656⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4356,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1044,Z5323,Z1044,Z1044⟩,⟨(R (R Z2077 u100 100) u103 103),Z6184,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u88 Z2914 88),Z7048,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4720 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5466,Z1358,Z1358⟩,⟨Z2246,Z6488,Z2246,Z2246⟩,⟨Z3318,Z7327,Z3318,Z3318⟩⟩,⟨⟨Z564,Z4872,Z564,Z564⟩,⟨(R Z1577 u63 63),Z5723,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6750,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3647,Z7668,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),Z5040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1836 36),(R (R Z5865 u63 63) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2683 36),Z6864,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3976,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,Z5052,Z771,Z771⟩,⟨Z1871,(R (R Z5871 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u114 Z2694 114),Z6869,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4380,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z5337,Z1058,Z1058⟩,⟨(R u57 Z2086 57),Z6212,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2925 u128 128),Z7064,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z456,Z4736,Z456,Z456⟩,⟨Z1381,(R Z5484 u109 109),Z1381,Z1381⟩,⟨(R u36 Z2251 36),Z6584,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3323,Z7372,Z3323,Z3323⟩⟩,⟨⟨Z581,(R (R (R Z4882 u63 63) u109 109) u127 127),Z581,Z581⟩,⟨Z1585,Z5734,Z1585,Z1585⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6758,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3663,Z7789,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5226,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨Z2761,Z6887,Z2761,Z2761⟩⟩,⟨⟨Z292,Z4536,Z292,Z292⟩,⟨(R u88 Z1118 88),Z5370,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2167,Z6281,Z2167,Z2167⟩,⟨(R u121 Z2960 121),Z7164,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z483,Z4780,Z483,Z483⟩,⟨(R u28 Z1401 28),Z5540,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2278,Z6652,Z2278,Z2278⟩,⟨Z3413,Z7495,Z3413,Z3413⟩⟩,⟨⟨Z621,Z4934,Z621,Z621⟩,⟨(R u65 Z1694 65),(R Z5766 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2605 114),(R Z6785 u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3719,Z7824,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z919 20),(R (R Z5267 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1968,Z6052,Z1968,Z1968⟩,⟨(R u126 Z2807 126),Z6918,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4595,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨Z2207,Z6352,Z2207,Z2207⟩,⟨(R u121 Z3047 121),Z7222,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z522,Z4809,Z522,Z522⟩,⟨Z1450,(R (R Z5583 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u126 Z2388 126),Z6704,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,Z7564,Z3470,Z3470⟩⟩,⟨⟨Z663,Z4962,Z663,Z663⟩,⟨(R u114 Z1758 114),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2642,Z6806,Z2642,Z2642⟩,⟨Z3784,Z7847,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4313,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5308,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1997 7),Z6136,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6969,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4670 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7293 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z551,Z4854,Z551,Z551⟩,⟨(R u62 Z1513 62),(R (R Z5637 u63 63) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2454,Z6732,Z2454,Z2454⟩,⟨Z3583,Z7623,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z713 7),Z5012,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1825 36),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2661,Z6850,Z2661,Z2661⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3996,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z780,Z5194,Z780,Z780⟩,⟨Z1879,Z5906,Z1879,Z1879⟩,⟨Z2719,Z6875,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4396,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u87 87),Z5342,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u121 Z2117 121),Z6228,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2938 57),(R Z7075 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z467,Z4744,Z467,Z467⟩,⟨Z1387,Z5492,Z1387,Z1387⟩,⟨(R u36 Z2256 36),Z6600,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3337,(R Z7409 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4888 u63 63) u127 127),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5746 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2544 121),Z6762,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3675,Z7801,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4093,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R (R Z5234 u63 63) u127 127),Z859,Z859⟩,⟨Z1937,Z6012,Z1937,Z1937⟩,⟨Z2769,Z6893,Z2769,Z2769⟩⟩,⟨⟨Z296,(R (R Z4550 u63 63) u127 127),Z296,Z296⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z6296 u80 80),Z2177,Z2177⟩,⟨(R (R u121 Z2964 121) u122 122),Z7187,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z487,Z4784,Z487,Z487⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z5550 u63 63) u127 127),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2287,Z6668,Z2287,Z2287⟩,⟨Z3425,Z7499,Z3425,Z3425⟩⟩,⟨⟨Z631,Z4938,Z631,Z631⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6790 u80 80),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3737,Z7828,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4264,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R (R Z5276 u63 63) u127 127),Z958,Z958⟩,⟨Z1974,Z6076,Z1974,Z1974⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6925,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4616,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z5412,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z6376,Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z7261,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z529,Z4819,Z529,Z529⟩,⟨Z1484,Z5606,Z1484,Z1484⟩,⟨(R u126 Z2394 126),Z6714,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7603,Z3501,Z3501⟩⟩,⟨⟨Z683,Z4975,Z683,Z683⟩,⟨Z1791,(R (R Z5801 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2646,Z6812,Z2646,Z2646⟩,⟨Z3823,Z7852,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4328,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,⟨(R (R u20 Z993 20) u24 24),(R (R Z5312 u63 63) u127 127),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z2044,Z6151,Z2044,Z2044⟩,⟨(R Z2899 u64 64),Z7022,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5442 u63 63) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2239,Z6460,Z2239,Z2239⟩,⟨(R u62 Z3183 62),(R Z7302 u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z555,Z4859,Z555,Z555⟩,⟨(R u62 Z1519 62),Z5650,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6741,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3610,Z7627,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5020 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1829 36),(R (R Z5846 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2665,Z6856,Z2665,Z2665⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4022,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5205,Z811,Z811⟩,⟨Z1894,Z5956,Z1894,Z1894⟩,⟨Z2731,Z6879,Z2731,Z2731⟩⟩,⟨⟨Z267,Z4414,Z267,Z267⟩,⟨Z1082,Z5347,Z1082,Z1082⟩,⟨(R Z2131 u109 109),Z6244,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2945 57),Z7105,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,Z4749,Z473,Z473⟩,⟨(R Z1391 u92 92),Z5504,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2260 36),Z6616,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3375,(R Z7421 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z599,(R (R Z4900 u63 63) u127 127),Z599,Z599⟩,⟨(R u28 Z1612 28),Z5750,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2551 121),Z6766,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,Z7810,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u114 Z897 114),(R (R Z5246 u63 63) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1951,Z6028,Z1951,Z1951⟩,⟨(R u62 Z2780 62),Z6897,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4562,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u88 Z1222 88),(R Z5382 u109 109),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2186 u122 122),(R Z6320 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3018,(R Z7197 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z491,Z4792,Z491,Z491⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5562 u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2293 u100 100),Z6681,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3441,Z7547,Z3441,Z3441⟩⟩,⟨⟨(R Z650 u109 109),(R Z4944 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,⟨Z2620,Z6794,Z2620,Z2620⟩,⟨Z3756,Z7833,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4286,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5288 u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),Z6095,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,(R Z6938 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),(R Z4633 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R Z5416 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z6396,Z2222,Z2222⟩,⟨(R Z3092 u64 64),Z7267,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z541,Z4829,Z541,Z541⟩,⟨(R Z1496 u94 94),Z5615,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2423,Z6718,Z2423,Z2423⟩,⟨Z3517,Z7608,Z3517,Z3517⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4989,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5815 u63 63) u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2651,Z6816,Z2651,Z2651⟩,Z3828⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4342,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1032,(R Z5319 u109 109),Z1032,Z1032⟩,⟨Z2071,Z6172,Z2071,Z2071⟩,⟨(R u88 Z2908 88),(R Z7038 u80 80),(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u65 Z427 65),Z4714,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),Z5461,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,Z6476,Z2243,Z2243⟩,⟨(R u126 Z3198 126),Z7318,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u28 Z560 28),Z4866,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1555,Z5714,Z1555,Z1555⟩,⟨Z2481,Z6746,Z2481,Z2481⟩,⟨Z3642,Z7632,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R Z5032 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1833 36),(R (R Z5851 u63 63) u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u20 Z2673 20),Z6860,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4038,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5214 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5972 u80 80),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2740,Z6883,Z2740,Z2740⟩⟩,⟨⟨Z287,Z4464,Z287,Z287⟩,⟨(R u88 Z1106 88),Z5364,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2160,Z6268,Z2160,Z2160⟩,⟨(R u121 Z2956 121),Z7153,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z479,Z4773,Z479,Z479⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5513 u109 109),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2271,Z6636,Z2271,Z2271⟩,⟨Z3385,(R Z7484 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z609,Z4921,Z609,Z609⟩,⟨(R u1 Z1666 1),Z5757,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2596 114),Z6778,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3713,Z7820,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z909 114),Z5263,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1961,(R Z6041 u80 80),Z1961,Z1961⟩,⟨(R u62 Z2792 62),Z6909,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4584,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R Z5392 u109 109),(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨Z2198,(R Z6336 u80 80),Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z7213,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z514,Z4797,Z514,Z514⟩,⟨(R u28 Z1413 28),(R (R Z5571 u63 63) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2316 u46 46),Z6691,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3447,Z7558,Z3447,Z3447⟩⟩,⟨⟨Z654,Z4952,Z654,Z654⟩,⟨(R u114 Z1746 114),(R (R Z5787 u63 63) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2635,Z6801,Z2635,Z2635⟩,⟨Z3760,Z7838,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4306,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z974 20),Z5296,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1992 7),(R Z6112 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u63 63),Z6957,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,(R Z5423 u109 109),Z1288,Z1288⟩,⟨Z2226,Z6420,Z2226,Z2226⟩,⟨(R (R Z3121 u92 92) u122 122),Z7278,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z546,Z4836,Z546,Z546⟩,⟨(R u62 Z1504 62),(R (R Z5624 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6726,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3531,Z7615,Z3531,Z3531⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5008,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1821 36),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2657,Z6825,Z2657,Z2657⟩,Z3833⟩⟩,⟨⟨⟨Z194,Z4358,Z194,Z194⟩,⟨Z1046,Z5325,Z1046,Z1046⟩,⟨(R (R Z2078 u100 100) u103 103),Z6188,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2916,Z7054,Z2916,Z2916⟩⟩,⟨⟨Z436,Z4722,Z436,Z436⟩,⟨Z1359,(R (R Z5472 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u36 Z2247 36),Z6492,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3319,Z7328,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z565 28),Z4874,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1578 u63 63),(R (R Z5724 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6751,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3651,Z7682,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5041 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1837 36),(R (R Z5867 u63 63) u127 127),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u20 Z2684 20),Z6865,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35323 ok35323)
