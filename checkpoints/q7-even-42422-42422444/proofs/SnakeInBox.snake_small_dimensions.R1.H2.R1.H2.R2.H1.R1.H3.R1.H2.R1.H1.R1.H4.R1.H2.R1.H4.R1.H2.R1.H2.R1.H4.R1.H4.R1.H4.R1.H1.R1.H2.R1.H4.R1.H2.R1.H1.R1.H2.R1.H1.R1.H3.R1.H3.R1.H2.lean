import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s24861 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412679151501408124952) (lf 90117) (lf 90117)) (node (lf 15100813465) (lf 1130512369530224682) (lf 15100813465) (lf 15100813465)) (lf 14027448523) (lf 17249018081)) (node (node (lf 81000833945388945089052676) (lf 8486421102795223040044) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316684945203691532) (lf 8191102041038283653128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 135804653068487) (lf 3211569)) (node (node (lf 14161240211) (lf 9150566961834990714964) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 7969687075554907602964) (lf 105015911276715) (lf 105015911276715)) (lf 122610245099727) (lf 3457387)) (node (node (lf 102815008792731) (lf 138004682342412) (lf 102815008792731) (lf 102815008792731)) (node (lf 14430101703) (lf 972867686445547556) (lf 14430101703) (lf 14430101703)) (lf 8121032807) (lf 963886877550231636))) (node (node (node (lf 1335431) (lf 9150620972045170425880) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 1130525565012131902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15101206733) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 8412724198492798189612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 6051198665889813790732) (lf 3154468903) (lf 3154468903)) (lf 66526426882073) (lf 3211591)) (node (node (lf 84023517438318590189256710) (lf 8486511197877514797142) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015844126878) (lf 720658410730946582) (lf 105015844126878) (lf 105015844126878)) (lf 1585320401054597152) (lf 3424633)) (node (node (lf 10477894764999764770828) (lf 1130507970141470742) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 972891882010476680) (lf 130853024628774) (lf 972891882010476680) (lf 972891882010476680)) (lf 131407076245678) (lf 1035951068658057312))) (node (node (node (lf 10000375941) (lf 8265060165114212745244) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1130522267685158992) (lf 11879620745) (lf 11879620745)) (lf 14698569923) (lf 3293455)) (node (node (lf 5435957261) (lf 8486484160886587736122) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842879504) (lf 7453160222693544607756) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 16711885013) (lf 3490133)) (node (node (lf 48929945346057) (lf 8486529217773582450784) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 7969885235038023893014) (lf 13624713411) (lf 13624713411)) (lf 15369789603) (lf 3441023)) (node (node (lf 6375612447) (lf 1130512368456482842) (lf 6375612447) (lf 6375612447)) (node (lf 113263389532354) (lf 1071975471321382974) (lf 113263389532354) (lf 113263389532354)) (lf 2056419) (lf 8264843990133075312664))) (node (node (node (lf 9739988966106397196292) (lf 8486511165991677591580) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 7969660047360073564168) (lf 837765199746654370) (lf 837765199746654370)) (lf 52232775720983) (lf 3277089)) (node (node (lf 14027202705) (lf 9150593979034708475980) (lf 14027202705) (lf 14027202705)) (node (lf 1343636) (lf 1071953477733056524) (lf 1343636) (lf 1343636)) (lf 120410684874907) (lf 3514795)) (node (node (lf 119307817394325) (lf 1130500272620437512) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111747289283) (lf 999883786651680794) (lf 117111747289283) (lf 117111747289283)) (lf 56631493189671) (lf 1008892087498440732)) (node (node (lf 14966841503) (lf 1130507971080994852) (lf 14966841503) (lf 14966841503)) (node (lf 130305886871693) (lf 130855440547914) (lf 130305886871693) (lf 130305886871693)) (lf 1693419988130267224) (lf 8264979098121896673304)))) (node (node (node (node (lf 548871) (lf 8265123213309972791320) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 1130525563669954602) (lf 2617548835) (lf 2617548835)) (lf 13893198023) (lf 3187075)) (node (node (lf 774704907479523460) (lf 8412670155297269645356) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 882780300735184904) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571270) (lf 3309881)) (node (node (lf 10268876947) (lf 8486529211176512684116) (lf 10268876947) (lf 10268876947)) (node (lf 1126004372998078618) (lf 7969930269934786052116) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1008928926708973726) (lf 3375473)) (node (node (lf 120407194820755) (lf 1130494775867523092) (lf 120407194820755) (lf 120407194820755)) (node (lf 8486466157489704943750) (lf 7969849215037097885734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 199018786078794) (lf 1035944469373550603))) (node (node (node (lf 1597603) (lf 8043555121041219354652) (lf 1597603) (lf 1597603)) (node (lf 1417381) (lf 1130514570298343492) (lf 1417381) (lf 1417381)) (lf 1728595) (lf 3293449)) (node (node (lf 1695889) (lf 1026915280154820652) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 7010429357724455305228) (lf 11879702695) (lf 11879702695)) (lf 66526963769369) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 1026938369899003990) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17248428193) (lf 747680008495218710) (lf 17248428193) (lf 17248428193)) (lf 123709622460577) (lf 3187075)) (node (node (lf 88521223397525) (lf 1130522263792844822) (lf 88521223397525) (lf 88521223397525)) (node (lf 118761216049288) (lf 7969876238833885413418) (lf 118761216049288) (lf 118761216049288)) (lf 24696913968) (lf 1117015860944044043))) (node (node (node (lf 13221666949) (lf 7896161312436369653788) (lf 13221666949) (lf 13221666949)) (node (lf 11812520072) (lf 1130525566756962392) (lf 11812520072) (lf 11812520072)) (lf 48933972254741) (lf 3277079)) (node (node (lf 3288604689) (lf 8486511182484352008250) (lf 3288604689) (lf 3288604689)) (node (lf 1450129) (lf 6272586616372495335436) (lf 1450129) (lf 1450129)) (lf 136904298930329) (lf 3424599)) (node (node (lf 1677893641) (lf 1117015860944126048) (lf 1677893641) (lf 1677893641)) (node (lf 14161600707) (lf 936831192845123606) (lf 14161600707) (lf 14161600707)) (lf 55531981545509) (lf 702645113813434392)) (node (node (lf 4228112407) (lf 1130525562596212762) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 8191291225207982391364) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 9150287705672744402968))) (node (node (node (lf 1122437) (lf 9150611967044938924060) (lf 1122437) (lf 1122437)) (node (lf 102266259726498) (lf 7231799291609604079624) (lf 102266259726498) (lf 102266259726498)) (lf 12617996333166656897046) (lf 3211559)) (node (node (lf 1812111379) (lf 9150621000632472748108) (lf 1812111379) (lf 1812111379)) (node (lf 319511) (lf 1071971069919363084) (lf 319511) (lf 319511)) (lf 1126020317460381850) (lf 3424613)) (node (node (lf 972865490711117960) (lf 666609718516678668) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14295801989) (lf 7969876233336327274528) (lf 14295801989) (lf 14295801989)) (lf 131407143526567) (lf 981879282806915079)) (node (node (lf 10625473221738958618640) (lf 1130496976098770982) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1062963875027697860) (lf 999917871512141912) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17181909208) (lf 8412634115505134338072)))) (node (node (node (node (lf 548883) (lf 8412724187497681911832) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1130514568956166192) (lf 11476967587) (lf 11476967587)) (lf 16040714439) (lf 3285391)) (node (node (lf 918828892453707908) (lf 8265105209906579554348) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907620) (lf 972852293282758664) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9076798002144061472918) (lf 3506491)) (node (node (lf 10268876933) (lf 9150621005030519259220) (lf 10268876933) (lf 10268876933)) (node (lf 4094124061) (lf 130851816669204) (lf 4094124061) (lf 4094124061)) (lf 1843297) (lf 3482023)) (node (node (lf 981886983952629915) (lf 1130514567077117972) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14564335815) (lf 891803992664358950) (lf 14564335815) (lf 14564335815)) (lf 15906676941) (lf 1026938371845161046))) (node (node (node (lf 1409359877) (lf 774704904928591900) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1130517868967493702) (lf 1368103) (lf 1368103)) (lf 6107586579) (lf 3244301)) (node (node (lf 1433759) (lf 1116987273641803820) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 7674512144379207122956) (lf 12819226795) (lf 12819226795)) (lf 15101272279) (lf 3457357)) (node (node (lf 1253401) (lf 8412724223781565628506) (lf 1253401) (lf 1253401)) (node (lf 140750240481440) (lf 7453340372176197894166) (lf 140750240481440) (lf 140750240481440)) (lf 1153045214564909216) (lf 3416479)) (node (node (lf 87971467575444) (lf 138004682424342) (lf 87971467575444) (lf 87971467575444)) (node (lf 58829979607107) (lf 1071978768514138154) (lf 58829979607107) (lf 58829979607107)) (lf 811091) (lf 126452897759334))) (node (node (node (lf 319495) (lf 9150539909450900865052) (lf 319495) (lf 319495)) (node (lf 58827026571307) (lf 16846274664) (lf 58827026571307) (lf 58827026571307)) (lf 119311307415701) (lf 3277083)) (node (node (lf 10805715085) (lf 9150620990736868098106) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 7969732107153134878732) (lf 1466531) (lf 1466531)) (lf 52232909905947) (lf 3473755)) (node (node (lf 48930482233353) (lf 138001997799494) (lf 48930482233353) (lf 48930482233353)) (node (lf 8338874188302428700867) (lf 999881587628425238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13134604253569890156580) (lf 954846692946640920)) (node (node (lf 10805829783) (lf 1130496975696117792) (lf 10805829783) (lf 10805829783)) (node (lf 44535388872717) (lf 130855037894724) (lf 44535388872717) (lf 44535388872717)) (lf 958565) (lf 8043555118842196099096))) (node (node (node (lf 106507) (lf 7896044227642150830124) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8191029983444245594120) (lf 26941055131661) (lf 26941055131661)) (lf 135804653084887) (lf 3162411)) (node (node (lf 10134659219) (lf 8412679184486756958292) (lf 10134659219) (lf 10134659219)) (node (lf 20938948632) (lf 999876090070286348) (lf 20938948632) (lf 20938948632)) (lf 6510338139) (lf 3408231)) (node (node (lf 50031738724379) (lf 1130494775330652172) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027664488512300269574) (lf 1071971071261540384) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407143297191) (lf 1026915279751708683)) (node (node (lf 10805829789) (lf 1130514568285077542) (lf 10805829789) (lf 10805829789)) (lf 1062963875027648652) (lf 2105595) (lf 8043735262827291246616)))) (node (node (node (node (lf 1204357) (lf 8486529178191163850776) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1130512370872401982) (lf 12013887651) (lf 12013887651)) (lf 6510223437) (lf 3449251)) (node (node (lf 253963) (lf 8412697176895033917484) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 130851011362824) (lf 1433647) (lf 1433647)) (lf 66526426882133) (lf 3547567)) (node (node (lf 14295474325) (lf 8486484176279750525014) (lf 14295474325) (lf 14295474325)) (node (lf 516155) (lf 7231844335302459260950) (lf 516155) (lf 516155)) (lf 53332287299617) (lf 3424627)) (node (node (lf 18143888236565) (lf 1130491477466808342) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027366537) (lf 972868785957175334) (lf 14027366537) (lf 14027366537)) (lf 16040902862) (lf 1008926172358901850))) (node (node (node (lf 4630618117) (lf 8412553052910864777244) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1130522267282505802) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14295916691) (lf 3162383)) (node (node (lf 1187857) (lf 8043744288718243676218) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1071938084570038284) (lf 16040583343) (lf 16040583343)) (lf 14564384921) (lf 3375445)) (node (node (lf 18143619768329) (lf 8486529214475047567450) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 1071961174985654294) (lf 5033730115) (lf 5033730115)) (lf 6913040483) (lf 3539325)) (node (node (lf 1302559) (lf 1130496975293464602) (lf 1302559) (lf 1302559)) (node (lf 113813212455107) (lf 1071975470381858864) (lf 113813212455107) (lf 113813212455107)) (lf 2056439) (lf 136348502524010))) (node (node (node (lf 1368199) (lf 9150548916650155622428) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 7674476113383164837896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 117112082825364) (lf 3490077)) (node (node (lf 11879456905) (lf 963882477557563468) (lf 11879456905) (lf 11879456905)) (node (lf 12013838485) (lf 765688909446594572) (lf 12013838485) (lf 12013838485)) (lf 1558297154224209946) (lf 3375457)) (node (node (lf 119307280507029) (lf 1130485978969063432) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953940561512599404548) (lf 7969876230037792391194) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 125909249589412) (lf 1026904286984699928)) (node (node (lf 12819095707) (lf 1130514567882424352) (lf 12819095707) (lf 12819095707)) (node (lf 114912724082885) (lf 130855172112454) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 774702705905336344))) (node (node (node (lf 1155085) (lf 8486340038001930223660) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 7969714090555602108424) (lf 26941055082509) (lf 26941055082509)) (lf 135804250415255) (lf 3309867)) (node (node (lf 10403111059) (lf 8265123246295321624660) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 6124994653782087483412) (lf 32439015923739) (lf 32439015923739)) (lf 105784551419033653416149022) (lf 3228009)) (node (node (lf 85232590831888008332066826) (lf 1130512367516958732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 7969759141945038684196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108012517094375590) (lf 102263641948218)) (node (node (lf 123705863938201) (lf 138004682555430) (lf 123705863938201) (lf 123705863938201)) (lf 6376005711) (lf 3129438) (lf 954846691000483864))))) (node (node (node (node (node (lf 155653) (lf 8486466127796380549144) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 1130514568553513002) (lf 15100813457) (lf 15100813457)) (lf 14027448519) (lf 2105593)) (node (node (lf 81000834017446539126980612) (lf 9150503889449974857772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316686594672459788) (lf 1071947979906400264) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 122609976533143) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 8412724220483030745172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 7674566191972782178324) (lf 105015911276699) (lf 105015911276699)) (lf 122610245099679) (lf 3506539)) (node (node (lf 120407194837147) (lf 1130485979774369812) (lf 120407194837147) (lf 120407194837147)) (node (lf 15503843527) (lf 1071978768111484964) (lf 15503843527) (lf 15503843527)) (lf 8121032805) (lf 1008922873824018516))) (node (node (node (lf 1597575) (lf 1116976278525526040) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 138001460822078) (lf 1351843) (lf 1351843)) (lf 14027432081) (lf 3211529)) (node (node (lf 1187975) (lf 1008900881645305900) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 6124985642184786214924) (lf 4228243499) (lf 4228243499)) (lf 66526963769429) (lf 3227975)) (node (node (lf 118207768879251) (lf 1008923971389489238) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243169) (lf 7305658333195195957270) (lf 12819243169) (lf 12819243169)) (lf 123710025179345) (lf 3449251)) (node (node (lf 10478020867438799962132) (lf 1130512368188047382) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 114362498449544) (lf 7969786166841337839658) (lf 114362498449544) (lf 114362498449544)) (lf 131407076245678) (lf 1035951066443415563))) (node (node (node (lf 11074117765) (lf 8412634117704157593628) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 1130525566220091472) (lf 96768164659336) (lf 96768164659336)) (lf 14698569875) (lf 3326223)) (node (node (lf 2214731785) (lf 981886980462428218) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 7674521151578461880332) (lf 1450159) (lf 1450159)) (lf 14564368537) (lf 3539285)) (node (node (lf 5972893719) (lf 1026943867457142880) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 8191246163922941165590) (lf 14161584323) (lf 14161584323)) (lf 15504007363) (lf 3473791)) (node (node (lf 2080595991) (lf 1130514567479771162) (lf 2080595991) (lf 2080595991)) (node (lf 119860593524939) (lf 1071978769856315454) (lf 119860593524939) (lf 119860593524939)) (lf 2056403) (lf 8412417942723020161048))) (node (node (node (lf 1188959098322862084) (lf 1008892085552283676) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95669055742114) (lf 5903633718300100444168) (lf 95669055742114) (lf 95669055742114)) (lf 48934106488855) (lf 3195173)) (node (node (lf 7674638256168252833928) (lf 8486529206778466173004) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 417831) (lf 7969849200743446724620) (lf 417831) (lf 417831)) (lf 1126021967331868874) (lf 3539297)) (node (node (lf 720660063086346376) (lf 1130522262853320712) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14295867589) (lf 1071978767440396314) (lf 14295867589) (lf 14295867589)) (lf 1612345848116297798) (lf 1035913683047514123)) (node (node (lf 8191210140627843104918) (lf 1130514568150859812) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130306155323589) (lf 1071975472529342544) (lf 130306155323589) (lf 130306155323589)) (lf 140754200477912) (lf 8412553050711841521688)))) (node (node (node (node (lf 286731) (lf 8412697165899917639704) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 138004682588202) (lf 2885984291) (lf 2885984291)) (lf 14966972619) (lf 3195139)) (node (node (lf 918820095555379332) (lf 954857686116761644) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 8191246156226359771144) (lf 97318390243469) (lf 97318390243469)) (lf 8191327264458147414166) (lf 3359035)) (node (node (lf 10537312403) (lf 1026937270387376212) (lf 10537312403) (lf 10537312403)) (node (lf 1126004372998013082) (lf 8191291198819703324692) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1008928926708908190) (lf 3408241)) (node (node (lf 120409073901723) (lf 1130496974890811412) (lf 120409073901723) (lf 120409073901723)) (node (lf 14027382981) (lf 8191210143922015158310) (lf 14027382981) (lf 14027382981)) (lf 199018786078762) (lf 1117009264881107028))) (node (node (node (lf 873787397950718084) (lf 8264916049926136627228) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351813) (lf 1130525565414785092) (lf 1351813) (lf 1351813)) (lf 5839167571) (lf 3326217)) (node (node (lf 1302663) (lf 9150611975841031946284) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 7231790286609372577804) (lf 12819243183) (lf 12819243183)) (lf 14564384981) (lf 3195211)) (node (node (lf 963853893275631750) (lf 9150611998930776129622) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12752126112) (lf 1071947980845924374) (lf 12752126112) (lf 12752126112)) (lf 141302345375905) (lf 3219847)) (node (node (lf 88521223397517) (lf 999881588500840470) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663051) (lf 8191327239711350259754) (lf 1663051) (lf 1663051)) (lf 24696717360) (lf 1035953267681312868))) (node (node (node (lf 13221798021) (lf 8265096193911231774748) (lf 13221798021) (lf 13221798021)) (node (lf 11812503688) (lf 138004682965080) (lf 11812503688) (lf 11812503688)) (lf 12544308436063486623812) (lf 3162395)) (node (node (lf 5436088337) (lf 1008908578226700346) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 7969687071156861091852) (lf 1466419) (lf 1466419)) (lf 16711884953) (lf 3359067)) (node (node (lf 48929945329673) (lf 9150621013826612281444) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235342531) (lf 8191327228716233981974) (lf 15235342531) (lf 15235342531)) (lf 57731139018789) (lf 774702707851493400)) (node (node (lf 6375596055) (lf 137999044902938) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 1071971073677459524) (lf 44535388921925) (lf 44535388921925)) (lf 1728691) (lf 6862963498122637312024))) (node (node (node (lf 10268844169) (lf 9150620974244193681436) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 7305586267904576503816) (lf 1417261) (lf 1417261)) (lf 119311441748167) (lf 3227943)) (node (node (lf 1812127763) (lf 1117004865827848268) (lf 1812127763) (lf 1812127763)) (node (lf 4228276263) (lf 8191327223218675843084) (lf 4228276263) (lf 4228276263)) (lf 9224371956382669815962) (lf 3457381)) (node (node (lf 1269787) (lf 1130484879725854732) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 8191237162221244547104) (lf 15369543813) (lf 15369543813)) (lf 127008828350631) (lf 981879285827190828)) (node (node (lf 87046200935750735069642768) (lf 1130500274633703462) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 936861435992506508) (lf 1071978771601145944) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056411) (lf 8486421091800106762264)))) (node (node (node (node (lf 548899) (lf 8486511163792654336024) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1130517867491098672) (lf 11476983971) (lf 11476983971)) (lf 16040845519) (lf 3318163)) (node (node (lf 253969) (lf 8412679162496524402732) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 1071975467697504264) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9076798001593970114710) (lf 3522875)) (node (node (lf 117108257235077) (lf 1117009263874359380) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094009373) (lf 6272586621870053474326) (lf 4094009373) (lf 4094009373)) (lf 53332690018385) (lf 3506545)) (node (node (lf 981886983818403986) (lf 1130517865612050452) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14027382921) (lf 1071967773129261094) (lf 14027382921) (lf 14027382921)) (lf 15906676909) (lf 1035945571099918422))) (node (node (node (lf 2483101701) (lf 9150359765465805717532) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1130525565549002822) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14430150867) (lf 3260685)) (node (node (lf 1695903) (lf 9150503897146556252218) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 7969660049559096819724) (lf 16040452267) (lf 16040452267)) (lf 136904298930391) (lf 3490125)) (node (node (lf 18143619768341) (lf 8486511200076538052698) (lf 18143619768341) (lf 18143619768341)) (node (lf 17181311136) (lf 7969849206241004863510) (lf 17181311136) (lf 17181311136)) (lf 1153045214564843680) (lf 3441021)) (node (node (lf 87971467575436) (lf 1130491477735243802) (lf 87971467575436) (lf 87971467575436)) (node (lf 99739700883462732043010058) (lf 130853293064234) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811059) (lf 126450951569419))) (node (node (node (lf 581639) (lf 8265105201110486532124) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 5460866824533992112136) (lf 58827831877675) (lf 58827831877675)) (lf 118761551708356) (lf 3293467)) (node (node (lf 11879456909) (lf 1116994970223198266) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 738667311682322444) (lf 1466515) (lf 1466515)) (lf 52232909840411) (lf 3490139)) (node (node (lf 5972959257) (lf 138002266234954) (lf 5972959257) (lf 5972959257)) (node (lf 1613893) (lf 130851950886934) (lf 1613893) (lf 1613893)) (lf 13134604255219358924836) (lf 963853892201398296)) (node (node (lf 12819112095) (lf 1130500274231050272) (lf 12819112095) (lf 12819112095)) (node (lf 12248998395249496195084) (lf 1071967775276744774) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 958549) (lf 8264916047727113371672))) (node (node (node (lf 221195) (lf 8043618180232095678508) (lf 221195) (lf 221195)) (node (lf 33538124898341) (lf 675614717875765256) (lf 33538124898341) (lf 33538124898341)) (lf 122610110881943) (lf 3195179)) (node (node (lf 10403094675) (lf 8486466160781729382484) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1071978766500872204) (lf 1531963) (lf 1531963)) (lf 6510338135) (lf 3424615)) (node (node (lf 50031738740763) (lf 1130496974353940492) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736546106338197510) (lf 972865487422292000) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1108016365720846534) (lf 1035922479140667403)) (node (node (lf 10805829785) (lf 1130517866820010022) (lf 10805829785) (lf 10805829785)) (lf 1695823) (lf 2056429) (lf 8265096191712208519192)))) (node (node (node (node (lf 1335429) (lf 1026904285038542872) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1130514569895690302) (lf 15235113123) (lf 15235113123)) (lf 12396644407632502292496) (lf 3482023)) (node (node (lf 385055) (lf 8486484153190006341676) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 5534689831825006821388) (lf 3288719403) (lf 3288719403)) (lf 48934106603545) (lf 3178821)) (node (node (lf 14295408773) (lf 981902373625217110) (lf 14295408773) (lf 14295408773)) (node (lf 516143) (lf 7305631311597431685142) (lf 516143) (lf 516143)) (lf 1585320401457315920) (lf 3252619)) (node (node (lf 18143888236557) (lf 1130494776001740822) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564237449) (lf 1071975469710770214) (lf 14564237449) (lf 14564237449)) (lf 16040902830) (lf 1035947767908483083))) (node (node (node (lf 4630814725) (lf 8486340029205837201436) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 1130525565817438282) (lf 11879637157) (lf 11879637157)) (lf 14698602707) (lf 3211535)) (node (node (lf 1140957193) (lf 8412679170193105797178) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 5903633720499123699724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101272277) (lf 3391829)) (node (node (lf 2214797335) (lf 9150612001129799385178) (lf 2214797335) (lf 2214797335)) (node (lf 5570601027) (lf 7453367393773962166294) (lf 5570601027) (lf 5570601027)) (lf 7181475939) (lf 3359103)) (node (node (lf 2214846491) (lf 1130500273828397082) (lf 2214846491) (lf 2214846491)) (node (lf 120410416455883) (lf 1071978768916791344) (lf 120410416455883) (lf 120410416455883)) (lf 2023651) (lf 6346382606463792283672))) (node (node (node (lf 1630343) (lf 8265123215508996046876) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 5534689829625983565832) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 118761551593620) (lf 3522845)) (node (node (lf 14026940553) (lf 9150548943038434689100) (lf 14026940553) (lf 14026940553)) (node (lf 1458340) (lf 7674638245168773726220) (lf 1458340) (lf 1458340)) (lf 1558295504352788506) (lf 3408225)) (node (node (lf 88520954929289) (lf 1130488177992351752) (lf 88520954929289) (lf 88520954929289)) (node (lf 13758931139) (lf 882790196339834906) (lf 13758931139) (lf 13758931139)) (lf 1892455) (lf 1035911486239457304)) (node (node (lf 14966579355) (lf 1130517866417356832) (lf 14966579355) (lf 14966579355)) (node (lf 130306155323595) (lf 8191327257303536304202) (lf 130306155323595) (lf 130306155323595)) (lf 136356019618006) (lf 9150359763266782461976))) (node (node (node (lf 24740957888517) (lf 837764095804915756) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068316686594672508964) (lf 8191075019440519381000) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 122609976631495) (lf 3457325)) (node (node (lf 12013723795) (lf 8412697198885266473044) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051498) (lf 7010438369321756573716) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123710025195735) (lf 3359083)) (node (node (lf 85232590957989897477251082) (lf 1130514566540247052) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13893165251) (lf 765702103586127908) (lf 13893165251) (lf 13893165251)) (lf 1108016365720617126) (lf 1116994971229945914)) (node (node (lf 10805813393) (lf 1130500274902138922) (lf 10805813393) (lf 10805813393)) (lf 5302214727) (lf 3129406) (lf 9150539907251877609496))))) (node (node (node (node (node (lf 286725) (lf 963853890255241240) (lf 286725) (lf 286725)) (node (lf 8264866511433774596240) (lf 1130517867088445482) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14966989007) (lf 2105569)) (node (node (lf 112710479126669) (lf 7896161321232462676012) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 7453367386077380771848) (lf 97318390292645) (lf 97318390292645)) (lf 135804653068439) (lf 3260721)) (node (node (lf 1220629) (lf 8486511196778003169364) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 7969714097152671875092) (lf 105015911211163) (lf 105015911211163)) (lf 1008928926708973774) (lf 3539307)) (node (node (lf 102814874558611) (lf 1130488178797658132) (lf 102814874558611) (lf 102814874558611)) (node (lf 15503909063) (lf 130852890411044) (lf 15503909063) (lf 15503909063)) (lf 1621361843598311524) (lf 1026937272333533268))) (node (node (node (lf 1335443) (lf 7822194192156302082076) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 138004682752062) (lf 11611185315) (lf 11611185315)) (lf 15101206673) (lf 3227913)) (node (node (lf 1302673) (lf 9150593961442522431532) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 6272559594774731063308) (lf 4228243495) (lf 4228243495)) (lf 53332287332377) (lf 3260743)) (node (node (lf 118208171548823) (lf 9150593984532266614870) (lf 118208171548823) (lf 118208171548823)) (node (lf 17248542897) (lf 7969741119849947774998) (lf 17248542897) (lf 17248542897)) (lf 123710025179297) (lf 3473785)) (node (node (lf 10478020867438799962124) (lf 1130514567211335702) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118760544960648) (lf 792726999885283370) (lf 118760544960648) (lf 118760544960648)) (lf 7047094321) (lf 123154362876000))) (node (node (node (lf 13221601413) (lf 918820093004709916) (lf 13221601413) (lf 13221601413)) (node (lf 11812520100) (lf 138002668781648) (lf 11812520100) (lf 11812520100)) (lf 1744981) (lf 3162391)) (node (node (lf 3288473609) (lf 9150566947541339553850) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 7969669056758351577100) (lf 1450157) (lf 1450157)) (lf 16711950553) (lf 3359063)) (node (node (lf 18143619751945) (lf 9150612004428334268512) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 1071965573032230934) (lf 15235326147) (lf 15235326147)) (lf 15504007331) (lf 3506559)) (node (node (lf 4228112411) (lf 1130517866014703642) (lf 4228112411) (lf 4228112411)) (node (lf 119860459299010) (lf 130854635241534) (lf 119860459299010) (lf 119860459299010)) (lf 2056371) (lf 8486204919017992585240))) (node (node (node (lf 1188963496369373188) (lf 9150593952646429409308) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 102266259734699) (lf 6124994647185017716744) (lf 102266259734699) (lf 102266259734699)) (lf 52232641470535) (lf 3260709)) (node (node (lf 1204243) (lf 9150611993433217990732) (lf 1204243) (lf 1204243)) (node (lf 516135) (lf 7969876222341210996748) (lf 516135) (lf 516135)) (lf 1126021967331868826) (lf 3375461)) (node (node (lf 972861642219094152) (lf 137997836943368) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15369609413) (lf 1071953479075233824) (lf 15369609413) (lf 15369609413)) (lf 1612345848116297766) (lf 1116978478555529244)) (node (node (lf 1318945) (lf 1130525563267301412) (lf 1318945) (lf 1318945)) (node (lf 114912724033677) (lf 999913473465630800) (lf 114912724033677) (lf 114912724033677)) (lf 17181909238) (lf 837753100688637976)))) (node (node (node (node (lf 548875) (lf 981868288764755992) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1130507971886301232) (lf 2886000675) (lf 2886000675)) (lf 16040714443) (lf 3219847)) (node (node (lf 918828891648401540) (lf 9150539918246993887276) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 1071965572092706824) (lf 130304007577741) (lf 130304007577741)) (lf 9076798002144061571222) (lf 3391803)) (node (node (lf 14295408787) (lf 9150611997831264501844) (lf 14295408787) (lf 14295408787)) (node (lf 1126002723126591642) (lf 8191327227616722354196) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1008928926440472734) (lf 3441009)) (node (node (lf 837756402579759250) (lf 1130507970007253012) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14564253893) (lf 855775195645329446) (lf 14564253893) (lf 14564253893)) (lf 199018785882154) (lf 981902375571374166))) (node (node (node (lf 1089541) (lf 8412490002516081475612) (lf 1089541) (lf 1089541)) (node (lf 1876133) (lf 138004682801220) (lf 1876133) (lf 1876133)) (lf 6107603027) (lf 3178765)) (node (node (lf 1433735) (lf 1035922479409578028) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 7305577262904345001996) (lf 16040468655) (lf 16040468655)) (lf 136903762043093) (lf 3260747)) (node (node (lf 963857191877664902) (lf 9150621006130030886998) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 17181425840) (lf 7231979443291280621590) (lf 17181425840) (lf 17181425840)) (lf 1153045214564909264) (lf 3375485)) (node (node (lf 86322065875085) (lf 1130525562327777302) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979623499) (lf 972870984980430890) (lf 58829979623499) (lf 58829979623499)) (lf 202317119488048) (lf 1035953265466703883))) (node (node (node (lf 73735) (lf 8412670146501176623132) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 138003608305758) (lf 1400875) (lf 1400875)) (lf 12544308436063486623764) (lf 3195163)) (node (node (lf 5436219409) (lf 8486529196882861523002) (lf 5436219409) (lf 5436219409)) (node (lf 483379) (lf 7969714092754625363980) (lf 483379) (lf 483379)) (lf 9150593986187843240088) (lf 3391835)) (node (node (lf 5972893717) (lf 1117018059967381604) (lf 5972893717) (lf 5972893717)) (node (lf 14161633475) (lf 972859989864153110) (lf 14161633475) (lf 14161633475)) (lf 13134604255219359170628) (lf 837753102634795032)) (node (node (lf 6375858207) (lf 138004682457114) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 8191327254005001420868) (lf 44535388921869) (lf 44535388921869)) (lf 1126035161941164210) (lf 7822194189957278826520))) (node (node (node (lf 1187977) (lf 1116978477548781596) (lf 1187977) (lf 1187977)) (node (lf 26941055131685) (lf 7674521149379438624776) (lf 26941055131685) (lf 26941055131685)) (lf 119311441748119) (lf 3309863)) (node (node (lf 3422773267) (lf 8043744303011894837332) (lf 3422773267) (lf 3422773267)) (node (lf 4228177943) (lf 972854492306014220) (lf 4228177943) (lf 4228177943)) (lf 1826911) (lf 3506533)) (node (node (lf 32437673631771) (lf 1130485979237498892) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670172895966150788) (lf 882793494874718240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726941383) (lf 1008900883591462956)) (node (node (lf 10625756950164884652048) (lf 1130507971215212582) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1062963875027697804) (lf 130856380072024) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2056379) (lf 9150503878454858579992)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889886529028120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1130525564072607792) (lf 12013854883) (lf 12013854883)) (lf 8781650092566125297862) (lf 3350935)) (node (node (lf 385041) (lf 963864885371519020) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 999873891047030792) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1777753) (lf 3277117)) (node (node (lf 14295441557) (lf 8265123247394833252438) (lf 14295441557) (lf 14295441557)) (node (lf 1423171021246398492) (lf 6125039690877872898070) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 53332690018337) (lf 3359091)) (node (node (lf 981886983952621714) (lf 138004682407956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14564253833) (lf 936839988938145830) (lf 14564253833) (lf 14564253833)) (lf 15906480301) (lf 1035945568885194763))) (node (node (node (lf 4630585349) (lf 7822257242551085383708) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 138004682817606) (lf 15503515811) (lf 15503515811)) (lf 14698586323) (lf 3293453)) (node (node (lf 1695919) (lf 8412670162993851039802) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8191020978444014092300) (lf 12819226791) (lf 12819226791)) (lf 123709622509721) (lf 3178833)) (node (node (lf 13745439023113) (lf 1008926170412744794) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 8191210135125922136086) (lf 1597507) (lf 1597507)) (lf 1153045214162190496) (lf 3473789)) (node (node (lf 86321998758028) (lf 1130493676758532122) (lf 86321998758028) (lf 86321998758028)) (node (lf 99740291233317385855918090) (lf 8191327243009885143088) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 679987) (lf 1117019160485757030))) (node (node (node (lf 1122439) (lf 8412679153700431380508) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 7231754255613330292744) (lf 58827831894059) (lf 58827831894059)) (lf 118761551708308) (lf 3391773)) (node (node (lf 14026940557) (lf 8412670172889455689804) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 7969741114352389636108) (lf 12550824099) (lf 12550824099)) (lf 1558297154224275530) (lf 3277151)) (node (node (lf 5972893705) (lf 138002668888144) (lf 5972893705) (lf 5972893705)) (node (lf 55531042086981) (lf 7969714100451206758426) (lf 55531042086981) (lf 55531042086981)) (lf 129757741859012) (lf 981868290710913048)) (node (node (lf 14966595743) (lf 1130507970812559392) (lf 14966595743) (lf 14966595743)) (node (lf 1495239061920104460) (lf 1071975471858253894) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712130791) (lf 8412490000317058220056))) (node (node (node (lf 352267) (lf 8264979109117012951084) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 6125039683181291503624) (lf 24741897609229) (lf 24741897609229)) (lf 135804250415303) (lf 3244331)) (node (node (lf 12013707411) (lf 963886875604074580) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 130851279798284) (lf 33539064422427) (lf 33539064422427)) (lf 6376087639) (lf 3457383)) (node (node (lf 50031738707987) (lf 1130500272888872972) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736550504384708614) (lf 999887085186564128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1108016365720846502) (lf 1116987274648551468)) (node (node (lf 15100813471) (lf 1130522264866586662) (lf 15100813471) (lf 15100813471)) (lf 5436465227) (lf 2105581) (lf 8412670144302153367576)))) (node (node (node (node (lf 1597573) (lf 9150611964845915668504) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1130517868430622782) (lf 1351717) (lf 1351717)) (lf 14027448525) (lf 3514795)) (node (node (lf 647199) (lf 981879283881033772) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 5682263784414951669772) (lf 3288719399) (lf 3288719399)) (lf 66526963769431) (lf 3195205)) (node (node (lf 7822122132367603810436) (lf 9150566962934502342742) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819325103) (lf 7969714098252183502870) (lf 12819325103) (lf 12819325103)) (lf 1585320401457315872) (lf 3375481)) (node (node (lf 15944730714125) (lf 1130496975025029142) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335753) (lf 999890383721447462) (lf 14564335753) (lf 14564335753)) (lf 131407076245678) (lf 1117012563415990362))) (node (node (node (lf 9463472261) (lf 837755299711893532) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 138002266128458) (lf 11208532105) (lf 11208532105)) (lf 14430134467) (lf 3244303)) (node (node (lf 2214731789) (lf 8265123232001670463546) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 7010438364923710062604) (lf 1450033) (lf 1450033)) (lf 136904298930389) (lf 3424597)) (node (node (lf 48930482233367) (lf 9150621008329054142554) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033746499) (lf 7674728322658879438870) (lf 5033746499) (lf 5033746499)) (lf 7181492323) (lf 3383707)) (node (node (lf 2214846487) (lf 1130507970409906202) (lf 2214846487) (lf 2214846487)) (node (lf 120410282221763) (lf 8191327250706466537534) (lf 120410282221763) (lf 120410282221763)) (lf 2023635) (lf 6862891440528599253016))) (node (node (node (lf 1122313) (lf 9150566931048665137180) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 5903624711100845686792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1761367) (lf 3178785)) (node (node (lf 11879587985) (lf 8265123241897275113548) (lf 11879587985) (lf 11879587985)) (node (lf 1458324) (lf 7969786150348663422988) (lf 1458324) (lf 1458324)) (lf 122610245066907) (lf 3440993)) (node (node (lf 119307817394327) (lf 1130491476527284232) (lf 119307817394327) (lf 119307817394327)) (node (lf 14295802051) (lf 8191327230915257237530) (lf 14295802051) (lf 14295802051)) (lf 57731273482279) (lf 1035911484024225803)) (node (node (lf 12819095703) (lf 1130522264463933472) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082829) (lf 1071975472126689354) (lf 114912724082829) (lf 114912724082829)) (lf 2039929) (lf 7822257240352062128152))) (node (node (node (lf 42334217805837) (lf 9150422824656682041388) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 720650714149552136) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 122609976631447) (lf 3522861)) (node (node (lf 14161207443) (lf 8486484175180238897236) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455804051482) (lf 7674521155976508391444) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123710025195727) (lf 3391851)) (node (node (lf 85232590957988797898440714) (lf 1130517865075179532) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14430036163) (lf 7969786163542802956324) (lf 14430036163) (lf 14430036163)) (lf 7047274597) (lf 1035940071326973963)) (node (node (lf 15100813469) (lf 1130507971483648042) (lf 15100813469) (lf 15100813469)) (lf 6375989323) (lf 25636356158) (lf 8043744270026546003992))))) (node (node (node (node (node (lf 548869) (lf 9150548914451132366872) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1130522265135022122) (lf 1335331) (lf 1335331)) (lf 16040730831) (lf 3162371)) (node (node (lf 112711552966797) (lf 8265096202707324796972) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 7674728314962298044424) (lf 97318390292621) (lf 97318390292621)) (lf 135804116066455) (lf 3277113)) (node (node (lf 46731190542357) (lf 9150593983432754987092) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078634) (lf 8191075026037589147668) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8265145767599913156766) (lf 3285391)) (node (node (lf 120409073885339) (lf 1130491477332590612) (lf 120409073885339) (lf 120409073885339)) (node (lf 127008023044291) (lf 7305766428382346068006) (lf 127008023044291) (lf 127008023044291)) (lf 58830516477995) (lf 1035944471588290644))) (node (node (node (lf 1597587) (lf 7895981168451274506268) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 1130512371275055172) (lf 15369281699) (lf 15369281699)) (lf 1008921229322190992) (lf 3260681)) (node (node (lf 1433745) (lf 8486529189186280128556) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 6493920523659648335884) (lf 11879702699) (lf 11879702699)) (lf 66526426865689) (lf 3293511)) (node (node (lf 711652314142883974) (lf 8486529212276024311894) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17248542881) (lf 8191102048734865047574) (lf 17248542881) (lf 17248542881)) (lf 123710025113761) (lf 3506553)) (node (node (lf 10478020865789331144716) (lf 1130517865746268182) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 118761216065672) (lf 1071961176327831594) (lf 118761216065672) (lf 118761216065672)) (lf 24696914000) (lf 1117015861950873696))) (node (node (node (lf 11074183301) (lf 9150503880653881835548) (lf 11074183301) (lf 11074183301)) (node (lf 11141415048) (lf 138004682899536) (lf 11141415048) (lf 11141415048)) (lf 48933972369477) (lf 3227927)) (node (node (lf 5435957257) (lf 8412724206189379584058) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 675616916899020812) (lf 11879686289) (lf 11879686289)) (lf 15101272217) (lf 3408215)) (node (node (lf 2214797333) (lf 9150621011627589025888) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 7674755344256643710998) (lf 13624729795) (lf 13624729795)) (lf 1035953273856082082) (lf 126452897726475)) (node (node (lf 6375596059) (lf 1130522264061280282) (lf 6375596059) (lf 6375596059)) (node (lf 119860593516738) (lf 7969903274725300846660) (lf 119860593516738) (lf 119860593516738)) (lf 1859795) (lf 702645111867277336))) (node (node (node (lf 1188963496839159814) (lf 8486529180390187106332) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102266125508770) (lf 7010438362724686807048) (lf 102266125508770) (lf 102266125508770)) (lf 52232641372183) (lf 3162407)) (node (node (lf 1543675923) (lf 1035940071595622476) (lf 1543675923) (lf 1543675923)) (node (lf 516119) (lf 882782499758440460) (lf 516119) (lf 516119)) (lf 1126021967331803290) (lf 3391845)) (node (node (lf 972865490711134344) (lf 138004682309640) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13758931077) (lf 7674728328156437577760) (lf 13758931077) (lf 13758931077)) (lf 131407143526599) (lf 918828891043889196)) (node (node (lf 53328528777241) (lf 138004682539044) (lf 53328528777241) (lf 53328528777241)) (node (lf 130306155323533) (lf 130855843201104) (lf 130306155323533) (lf 130306155323533)) (lf 140754200477912) (lf 9150422813661565763608)))) (node (node (node (node (lf 286739) (lf 9150566928849641881624) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1130512369932877872) (lf 11208532131) (lf 11208532131)) (lf 14966972615) (lf 3252619)) (node (node (lf 918828892453732493) (lf 8043744281021662281772) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 7674755336560062316552) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076770979996205891734) (lf 3473723)) (node (node (lf 10537345173) (lf 1035944469642133588) (lf 10537345173) (lf 10537345173)) (node (lf 4094124077) (lf 972858890352525332) (lf 4094124077) (lf 4094124077)) (lf 1004422578034032798) (lf 3457393)) (node (node (lf 981871590655615122) (lf 1130512368053829652) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13356277897) (lf 7969885243834116915238) (lf 13356277897) (lf 13356277897)) (lf 1630361895557480490) (lf 1008923973335646294))) (node (node (node (lf 872488965) (lf 8486276978811053899804) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 1130514570432561222) (lf 15369281669) (lf 15369281669)) (lf 6107619411) (lf 3195149)) (node (node (lf 1695879) (lf 9150620983040286703660) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 7453151215494289850380) (lf 11745452199) (lf 11745452199)) (lf 119311441764505) (lf 3375437)) (node (node (lf 963857191810515078) (lf 1117010363385987158) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17181425824) (lf 7305766419586253045782) (lf 17181425824) (lf 17181425824)) (lf 1013431976446263456) (lf 3391869)) (node (node (lf 88521223348365) (lf 137998776467478) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 1071975469979205674) (lf 58829979639883) (lf 58829979639883)) (lf 958563) (lf 1117018060974129252))) (node (node (node (lf 188423) (lf 954848890023739420) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 138004683014238) (lf 32438747504683) (lf 32438747504683)) (lf 12544308436063486509076) (lf 3244315)) (node (node (lf 9731940489) (lf 9150611983537613340730) (lf 9731940489) (lf 9731940489)) (node (lf 1532083) (lf 8191075021639542636556) (lf 1532083) (lf 1532083)) (lf 1794139) (lf 3440987)) (node (node (lf 2214797321) (lf 1117019159479009382) (lf 2214797321) (lf 2214797321)) (node (lf 15235375299) (lf 1071975468637028374) (lf 15235375299) (lf 15235375299)) (lf 13134604255219359170596) (lf 918817895927611416)) (node (node (lf 10805829787) (lf 1130494776672829472) (lf 10805829787) (lf 10805829787)) (node (lf 42336231399437) (lf 1071978770258968644) (lf 42336231399437) (lf 42336231399437)) (lf 991349) (lf 7895981166252251250712))) (node (node (node (lf 1253513) (lf 7822257251347178405932) (lf 1253513) (lf 1253513)) (node (lf 33538393350187) (lf 7969669054559328321544) (lf 33538393350187) (lf 33538393350187)) (lf 122610110881991) (lf 3326247)) (node (node (lf 5570256915) (lf 8265105231896812109908) (lf 5570256915) (lf 5570256915)) (node (lf 991257) (lf 1071975467965939724) (lf 991257) (lf 991257)) (lf 53332690034775) (lf 3359079)) (node (node (lf 50029725442067) (lf 1130488178260787212) (lf 50029725442067) (lf 50029725442067)) (node (lf 1630279) (lf 1071964474191675424) (lf 1630279) (lf 1630279)) (lf 135805726941351) (lf 1026915282100977708)) (node (node (lf 10625756950164884619280) (lf 1130512369261789222) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1062962225558880396) (lf 130856782725214) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 25502318652) (lf 7896161310237346398232)))) (node (node (node (node (lf 1106053) (lf 9150593950447406153752) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 138004682637360) (lf 15235080355) (lf 15235080355)) (lf 1712209) (lf 3416479)) (node (node (lf 647185) (lf 9150548925446248644652) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 1071978766232436744) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332287348821) (lf 3350935)) (node (node (lf 10537312389) (lf 8412697199984778100822) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 7010483406417541988374) (lf 1564735) (lf 1564735)) (lf 53332689952801) (lf 3391859)) (node (node (lf 1286173) (lf 1130488178931875862) (lf 1286173) (lf 1286173)) (node (lf 14564335813) (lf 8191327237512327004198) (lf 14564335813) (lf 14564335813)) (lf 130307430383788) (lf 1117010364392734806))) (node (node (node (lf 2483134469) (lf 8264979100320919928860) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1130517869235929162) (lf 15503581351) (lf 15503581351)) (lf 14295916739) (lf 3326221)) (node (node (lf 927837191354318982) (lf 9150539925943575281722) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 666609717644263436) (lf 16040452263) (lf 16040452263)) (lf 16711885015) (lf 3211601)) (node (node (lf 1677910037) (lf 9150593986731289870426) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 855766399552307222) (lf 4765294659) (lf 4765294659)) (lf 1859683) (lf 3506557)) (node (node (lf 87971467526284) (lf 1130494776270176282) (lf 87971467526284) (lf 87971467526284)) (node (lf 99740291233317385788735498) (lf 972874283515314224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1666395640378834994) (lf 1117019159478976523))) (node (node (node (lf 1237127) (lf 963856089278496796) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 7453115184498247565320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 972894631594852500) (lf 3473693)) (node (node (lf 10805715081) (lf 9150539935839179931724) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 7969759128750899150860) (lf 12550824083) (lf 12550824083)) (lf 1558297154224275482) (lf 3318163)) (node (node (lf 88520954929301) (lf 16846274677) (lf 88520954929301) (lf 88520954929301)) (node (lf 11953868503918561476612) (lf 8191120065332397817882) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 129757741858980) (lf 1008889888475185176)) (node (node (lf 10671579287) (lf 1130512368859136032) (lf 10671579287) (lf 10671579287)) (node (lf 1495237412451287052) (lf 1071978770393186374) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712130775) (lf 8486276976612030644248))) (node (node (node (lf 614411) (lf 8412553061706957799468) (lf 614411) (lf 614411)) (node (lf 33538393350181) (lf 7231844327605877866504) (lf 33538393350181) (lf 33538393350181)) (lf 119311441649815) (lf 3260715)) (node (node (lf 14161191059) (lf 9150548947436481200212) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 5903633724897170210836) (lf 34638576050203) (lf 34638576050203)) (lf 6376087631) (lf 3178857)) (node (node (lf 85231410240267290920763402) (lf 1130507969470382092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736550504854511622) (lf 130852621975584) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1071983720075411622) (lf 1035930175722176523)) (node (node (lf 10805813401) (lf 1130525563401519142) (lf 10805813401) (lf 10805813401)) (lf 5436465223) (lf 17181917420) (lf 8486457120597125791768)))) (node (node (node (node (lf 1204359) (lf 1035911484293300248) (lf 1204359) (lf 1204359)) (node (lf 1315106069726666786) (lf 1130522266477199422) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 15101206735) (lf 3383707)) (node (node (lf 647215) (lf 9150566939844758159404) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 5903624713299868942348) (lf 4228259887) (lf 4228259887)) (lf 53332287348761) (lf 3162439)) (node (node (lf 5838675991) (lf 8412724221582542372950) (lf 5838675991) (lf 5838675991)) (node (lf 12819325087) (lf 8191075027137100775446) (lf 12819325087) (lf 12819325087)) (lf 12986944728738332016672) (lf 3408249)) (node (node (lf 18143888187405) (lf 1130500273559961622) (lf 18143888187405) (lf 18143888187405)) (node (lf 118761216065732) (lf 1071978768245702694) (lf 118761216065732) (lf 118761216065732)) (lf 16040706222) (lf 1026943869403299936))) (node (node (node (lf 10000343173) (lf 9150422815860589019164) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 138004682850378) (lf 11879637129) (lf 11879637129)) (lf 14430134419) (lf 3260687)) (node (node (lf 3288473613) (lf 8412697184591615311930) (lf 3288473613) (lf 3288473613)) (node (lf 3288702993) (lf 7231799293808627335180) (lf 3288702993) (lf 3288702993)) (lf 123709622493337) (lf 3473749)) (node (node (lf 1677910025) (lf 1117012562409242714) (lf 1677910025) (lf 1677910025)) (node (lf 13356277955) (lf 7969876227838769135638) (lf 13356277955) (lf 13356277955)) (lf 15504023779) (lf 3408255)) (node (node (lf 4228128799) (lf 1130511268944838682) (lf 4228128799) (lf 4228128799)) (node (lf 120410416439491) (lf 972881980096708670) (lf 120410416439491) (lf 120410416439491)) (lf 2023603) (lf 7822122132363240767512))) (node (node (node (lf 9739988966106397196292) (lf 8412724189696705167388) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 7674512142180183867400) (lf 102815948431523) (lf 102815948431523)) (lf 52232775721031) (lf 3244321)) (node (node (lf 14027071633) (lf 9150566957436944203852) (lf 14027071633) (lf 14027071633)) (node (lf 11946721428) (lf 792710507210866700) (lf 11946721428) (lf 11946721428)) (lf 122610245001371) (lf 3490145)) (node (node (lf 88520954912905) (lf 1130494775062216712) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369543875) (lf 972862188887408666) (lf 15369543875) (lf 15369543875)) (lf 57731273252903) (lf 1116976279532273688)) (node (node (lf 14966579351) (lf 138004682506272) (lf 14966579351) (lf 14966579351)) (node (lf 112713566560397) (lf 999910174930747466) (lf 112713566560397) (lf 112713566560397)) (lf 8121032793) (lf 8043618169236979400728))) (node (node (node (lf 80999653353768227677749252) (lf 8412634126500250615852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316686594672508940) (lf 7010510420318724866056) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 118211661586583) (lf 3178801)) (node (node (lf 12013756563) (lf 981901274113589332) (lf 12013756563) (lf 12013756563)) (node (lf 11584825526706189451290) (lf 7969669061156398088212) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123710025195679) (lf 3441003)) (node (node (lf 85232590957989897410068490) (lf 1130525561656688652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503777987) (lf 792723701350400036) (lf 15503777987) (lf 15503777987)) (lf 66527500755045) (lf 1117004866834595916)) (node (node (lf 10805780625) (lf 1130511270018580522) (lf 10805780625) (lf 10805780625)) (lf 6375989319) (lf 25636356158) (lf 8265105198911463276568))))))
set_option maxRecDepth 524288 in
private def p24861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c03a85ed0bd61dac050824f04a205dc461864b09e2182432e81ea8ed703ac027876a989717b42f5819090e717c42f6832105560cca3b5c6390c7618f4304860d0c1e1974326864703d605e427781208ed3076430b41ed81e2049a049c6450e521882035c06b03da17ac3b480931052282c2e185b9014a07840ee81d903a6293c4d889cd01d6312c51f8c2d18b907b64148a0b0bd617b40358873113a09543b58769012601d42e185b918c2187c05380b50556285c62681ed148e277c6058a4f188a3144062896702b60e740968393091131862f689b110e321c41904c5d946a124c233888e90e30ad417489f880d720a40358a0a904f1cf438a406b904e024c2f5807500d6293c30f80a7016a0a6415a82ab13f2285c0288c5c80d701d40358827012617b41908c450bd602d414c82b50556314c4fc8a17139a014462884d3189a02fc4388a3e98bf0f741e148718786291c1ee898080d701ac52789b1009e209c04985eb10e2029c05a829905560ac450b8a0b00ea31760f68c4d18b3277c6058a4690e3209c30fc5ed064101ae4d8804f104e17b4622806b00ee134c4e683210bd617b40c88093014e02d414c82ab142e07b462889df017e06ac4c045558c2619b2035c4f109ea13b4413855500d6255c2f885ed0bd6170c2dc8a3f185a20a42498a0b112221c444a853b0b121bec30f872d18b227340c88195004e0f1c2008c5b83fa14ca62cc2f50bdd209e2f885eb0b8616e405280b303c207740ec81d3149e27344ef84f509e2134c6248a3f185a0f0c2498827112206cc1ee853298ab1cfc37ec7310df9190633680a10c261902629c5ed0bd6314a414c5ed056209920b6c1b90bda17ac0dd81bd18a9024e2f681b9064206e42f580b5056a0aac1588c5713f2285c5058a4f041a142c0dc809b0132024c2f58c590582273433f81bb0c12277c33881fd04ae05cc0b6882898b317b42f58191032a07f407c89df037a26c262bc5ed0bd6072c0e38c5593622734629c0f90329314616080a10cfe313e3948638989b17ac06682c10cfe182431c80a107ea0fdc60341ed8bda17ac06482c10cfe1a1430486110c7219840508c45149e142c28881ed032e31240c889cc989727344ef8c49188a01cc2f685eb09a622744398255105205e40d981b10c9a1944020808d0c1a18441e4863b0d5a0ecc0508339019628b41f28a469893065c0cc819b132a2604623c041011131162f583ff07fa301e51a8c2d147d22b62f680ab015a0c8244dc0a7064115562aa85f10b721792387c5a90c37186c38745e78bf62fe42f045558bce311452885f30b8215542dc858111360e342b9489b8bd622b444d836506be301c4404c458b8217cc2aa85eb1889179e2f385f30be217ac2e085b90aaa178c622c36506be22c444f8883180f0f141d68a3e915308b416d46178bda17ac0ca45e79496177c528406b80d60c5c60388ab0bce1c5c30b88998e7e17ea035c5eb113222842788a4f03c201ac05a850a8bcf17b42f588990be2179c19081e103ea293c29884f50966224a2f3c5ed10ee0b342f588991152255c2f885b9056a3114453853d0b6e10b444484bd0bcd31162e085b90ae9301e2f68877062e17ec39d861f0e5a31142f682650642282c0ec89cd05ea301a622c2ab0be20ccc17782010fa9310e1b1845280d707840358320987f085410b85cc982f0b24199461d8c3a1c9a3b7c1e70a39186625c848e8bd314742e9842b0dba1af422644af821e07fe16782dc80d717b40f0831711421dbc276831d0bfa1cec30f86b90db217a445582ef0faa186461f850b016e10ec0ff84af1112128c28d8417059201ac1678c2505ba043c08480e30492011c1118091047200ac2a185d9077a305c1c38350895f10ec257811508a930fe17787d50a02226461f84a311120b3c620c11505b930fe2e782cf05ba041408a8889085a113230cc8a10b9e0bbc3ea8893093a0b3c16e8105022a2224215844c8bd30c5c27685fd0e82186436488a10c0630f444985e9099613043ea888908561a6a61ec5d7096e180c2f146bd8e461af2348c6d30dc21a42365c73d0d951c6626b85b70d9e1c8c38c4c3b8d721b1639e86c4861717b4184830b05aa098a2a3c025004e151a61cc1fb010a06ca34dc49f0863047c234433b85620982104c5ef0e5a1ccc30f86190d961bbc37484d50a9a153c19d803b0aca08242184607855e098a218c42d08620d5c00a869b0e52181a61bc5f90b4e30d639d873d0e1130ce39087230db930c6184830d042230be1588262985b10241a383c691c7238c2be858311d1238e472858111c530ae30085e8861b17b41864507881e077c2418506985302a40598204984f1c1c3244c25859e0b6a611c1d50a1530862e88553183f17bc37487230e6530762eb85049837104c05b4c198c0617a260bc343068a0b642e64c1581ae07440ad82049827055c608c0f10239303e26285e8981b0dc420d869f0e521ad2112c109044a00aa248c2ad0b41122e24885bd091514ae29585f68a1318142fb45058a1202cc2824c0b83aa149c604c4050a15301e2e785ee980b1cf43964c0384260982600c71f0dcf1cc43734bff8bde19ec388873497fb16542fb4bfb8ae22fc2212c41f084a02da5fcc71d17ef1cf439d4bf58202063a5f9c437087200aa5f8c213055e08e22f0c5cf0bc1) (q (ReplayFast.packedGroup 6 0x329c12789ba80d701ac4c28ca700d626141918ca90bd617b44d98321058a07740f0889d1052265c4e489b9027613d4278816d0fb22254451823f096a059a0b6c9b7054209642ad859b02d926164da89bd063226124dacc53130a17ac2f885ed058a0cbc0e78319032a06444d080f303ee263409b87d8930b17b4162887a80d726146538985195201ac2f689e1136a077419049e18b8a271e11d82da936b265c17489b6930b26144de85c519660b6a4c2c5ed0b8a17ac2f8832f039e065407982dc80d727840358cb692df097433a871b0cd631a44adc55b0b3101ae1358829194e26e44dd826d04e226d44b78043001232a42f6806b01121de42f8833303ee1f9404685f303a61dac05b8985081a101c0a4814d07d2256c1cd89c6997b13cc2fe49e1863232f46298ca71342329c13585f10bda0ba4197832d13da073c161823b076a09944f0897704ea27f265fc1d9064132f618c89bd195232ee2f683210166167c0044cb9806a018a65bc5f1065932d611d832c99670c5c2f8832d04760b944db4cb1859a0bf2657c76b0665314e0eb8c52995717ac2f68caa995b17ac2f6802f006225dc4c68cab81e606b40c94ca985720022653c1d90bda0024652c2b90641328e166831905f91dae068876a930f04e409a8987076a25aa650c4130b3d327e2e085b9193b15e42d14c9b880e02da64cc29b053a27a264bc5790b35325600280629927104c285424f857a002415c824e99230cf400a4c8987fe0ff46444643819e190a623c0a5188d323e2f58a03185a2802646c5eb0786320c1e4802f0101322e32f86258e361892640c051190132264f88c2d13dd321e2f5845d08ce143c4fb468b8e7a1a2a642c0b30641320e2f58c2d078625e41ee8a30990300c402f4c7f8e5618ba602c5b70bde301438a4c7d8bfa1cee2f78c050e7531ee5fb86e498f328c462e8a42904f16dc41386e48cd3010c044425980ea01441068c6904b219a4395867298ef07f41994c7580a231a262ec40f18b931ce0dd819b0142020462fc6390e5218b2438c0450119190e01e80888c2b100462f46138d52028430a86428c13199c33686090c26188435388708c1f183c638c63d014131be05086390c7a182430786210d4621c6438806298db1c6c351428985120992635c233040e09a2634c20d0465319e19e837298bf17ac62f4c65867a119c1bc4c5d8bd63172631c02504d131861da89d298bb120c2874c57985a28ca627c9c1185a270a340c07f058218bc3958680989b100405b4c0d8e36191a439c6470e3618f2438c00706e51f7e039807513711dae0d78c468d5b1ca43224651809e00cc06181390c97017c308c0a10c1b313c31042c78e0e1942128c2b5049f17c42f6832103a60cca004c5f30bda0024128816d056a093c148821304d1093e162800882db094400485f30bda093c0dc816d13be0c8c14882b10641093e004824f058a285a127c25113f2002413585f30bda0af414882b104d200943b489cd00e6093c16380c913be074c190424f8bda0ac41348021049e0fcc62280b703c2293a163c29d00a23142128c2c7037209440048289141601d41458a17053607845278c4503ba26c402781d313be032405086390c1219fc13582c08a0f0ad419043b58356312a163c25100120a2c50b83b512ce031402682c713be0a24505829b04d617b44568321056a27e416086830c1e189417489b10a0e049c07889950062052402f4507809a0f96098815700be00c44ca43b5858e277c12880090516285c1448a0b053601d4135823d13f208341da815b05d226c21dac05114a20f94333866d0c12184c33f86a70582025c0668a4707320e4c5168a35066e0ed21f2c05100aa08cc174855f136228d4629812d09060e4c4e68a4f148e071c62643b58abe0dca19cc7290ccd0b1e0f2825100120a2c15fc5f106650a4e395864c84a3002416285f30bda0a4c14b82b104a1093e00485f30bda029c163824f05260a5c128c21104d1093e00482c700d717c40688332801320a4505806b049e0c8c50b8271130203444148a0b049e0c8c50b806b04e2260413689e7008602240d789950356273412881970011094650b814d0292292c4b3839d04a1002600483391361002615f806b1052282c1278323142e09c44c0826d13ce010c044808d0536074c03a85eb001207e451f84d3149e302c128ca470b4a29420fcc3c90bd630b41ef83dd146a28b4523805307ee0cdc0748a4f0816142c287851108ba30320bec7290d3d03a61fb8053038e028431c863d0c12183c35a86a3083613bc1b84009942e09c44c081af132a03a414d80750bd6002451f8c2d07be0f7451a8a4700a60fdc0be8a4f038e05e4050864d0e5618ea0bec5eb185a102c2858525073d002650b8271130206bc4ca80e907920a6c03a85eb04a2291c1fa800918ae293c0fc86ad0c2219440be825303ee20320fcc0750bda17ac1da83b304a60cf43ef8a3503f2141a004c1790c9a194430686110c761ab40508009076509461e485eb18160f945278a2d188a071c12842bf849e0c8c03582bf142d0ce612781d30bda21c2127c06b1052282c03a89df02da21cc05281e103ba076452789b1139a311409d8c4901d6093c05e80c3019626044b38a47007a02341e483dd07ca28fc51684d304a30ce40bc83b30ca21c1c356424f81d6) (ReplayFast.packedGroup 6 0x1902074c08f05720a6405a84d30bd603a468b8a1b143a0f0c1e383c9066a34ba074c08f056e0ab414c80b509a6071c03985eb02ea31cc61683c3078e0f2419a895b038e01cc64a8a13146203140744c95838e01cc02680c707f234bc67589ee98e7013451b89f1018e0fe4106820792b61902047c59f011e134c15f85ed081a0c8450d408f9a7a34e40ba82a318e6134c0e3807900e6013468f8a3701d6031c1fc80a10c7218ec394872b0c421ad4326867302ee167c51b80c70152081c047825682eb134c0e380730bd605cc0ba840d00460f1a639cd3d00ae01e40ba82a31a72167c03984d3146e031c0e3804d07f2028431e871b0d4618ec39586730c9a18e439486b50c42015c15f80a9082228bc1038257011e05dc072801100060dc4030897b88ba04c40944207809a3252047c1970be609ac1038089011e01141f44207946e0fe44bd807d09e2106a0bac4d3038e01cc0b98d3b191e34ac6394173946e0fe44f1407982e605d403c8ccf0572081c5104ccf857e17b41038c918642288203cc17102e601cc0268c9100f2105c6678299055a0ae41598cf713fa339c50680bb005e09c462f807e994b008c05b40e987fe31ba03ccc9100e617ac2f98ca5081a0f0c1e383c9066a0d041f88079199e0a6415c8cf701d2345a667cd39194b32442698ca49923134c2f585ed05ee333c0108023015a02bc1348cfe840f01cc2f682f7141232cc1598d3b04d227dc51d820704220a944f28033192234f45214c91809a031c1fa86410142156c31d85a30e5610443058c91146534f6203859e9a7310342cf4ca5857e17b46528a1a9a5b0ae42cf4ccf89a605cc03985ed05ee34b46678cb3056609a41038d3b145e34e4201859e9a7717b41598269005217ac20683c69a7301345178a3713e2104406383f9054a168c69bc55b0c8134b617b84d302e205cc03982bf009a17ac1b783ff18e634ac20b80df080e34cc5018d25078602ec01780b70792020414c8c5e9a570ffc2698073057e17ac2f989e3081a0f0c1e383c900520cd41a083f11a5a034469780b7056628124f1c04d0bda280c51b8cb30566031c4f14c7387fe0dbc2698073009a17ac6958417080e34cc50189d11a4a0f0c061802f079231cc69ac2990b3d34ce20385c10b7232cc1598c9c9a570ffc2698073057e17ac2f985ed1a5610341e183c7079200a419a834107e201e46968d2f1a4a34c615982689a5f01cc074c0c701d134b62f68299053e02dc13480d313f534ae02685ed13b2280c0618cb30566278e13489f104220a944f18cf1814200cc6784d29949e119c4d84d27930218545234cf7944228744bb84d319ed34965048973140a134c30a8a029a4732cc5054d21809a001c0304d1f935a134c4d24d1d9a3a0a8c50c8cd51449347665989fd140233546824d1b9a0a289268cc51103dd301e2f58c069a2f17ac50c8a21185a134c50d4ccf991e134c50447df8fbe333c0bf80eb136134561e483c29a2701140444d1193a206644c54d0f826a0182686c13502413126026813902410afe15f8c490b8a0b6a624c23b1891342e026802d00c5342619e8a3e9a0f134c51f4d058546282a681c0a1145a18e43948621009a32e2680ccb9145533fe1e38a0299fb0c4c6024cd185460bdc008801302fe0ec412e42bf816602c42cf82be98df013463742bf857e312412889df03a233444d84cfb946a0fec51f4cf98c72028267bc615143533d6026806699db336414f89fc99d708343204c4f8bd60ff41ff8c4e917b0bdc45e4ce78bd60ff41ff8a1b185a2862624c0b30162167c67381dd1892335e4fc82a5144931266768ce703a207746758cd7037202c402685ed13f227344ef8a25149e311403980a10c721ca43108c49141609a410889e7029e337a624ccd7139a01cc0dc804d188a028431d872b0ce6193405980a50bd60bdc106825704d631240bb817b0022000c2698a3f185a0f0c51a83c918e6260430a80e9148d315e62b8a3a99e70284678c6390e5218840314cef88ca3012676cce703a2030c4ef46418c8208ca675c1df19cf339c05980b10b3e26c2673c2e919cd1c5e39887170b6d33a610682f704d6095a673c0b10166167c4fc4ce5816602c42cf42bf83ca0afa66fc04d19bd338e31286828c2318440334ce188ba14442824cdf8066017a66ec55b0b4533365058ccd13cd336e026806099b30a8c14d8a0c99af073c0ec816c99ab15c42d14cab805e00c44b88cab1311334e026803500c132262f58c8899a30b9c5124c0d981a193a33cc6d70cf1333e66789cc999b08446664ccf85ee282a34bc6970d510a1e2f6828704c9317e62f80a0999b17b414282669997322c0f4498592ba2612664c04d017601fc0308cc78c4a18c2662c2f704ad330e21784ef09ad330603a82568297052c0a08982852b0a5c14a82a704d132ce2f689dc8d1b1cc434641458bd617b40c8861701e606dc03c8c53130e260c0a28998994f1a8c1b946378d2e18da31ac6790dae18d2334c0d3051619a24eec213055e09a24dac1e5065d26ce2f7871f0e621cba306c60d00c125764ae899902a225624aec141027a25724c2c9a913ba04e44b148a3867a0dc244ec3850925187630e86c0912b1cfc366c7310d991c863918720905326f462989a08d770c5c19742598e621aea0b6c5f1065d01ae0358cb700d6))) (q (ReplayFast.packedGroup 6 0x290617689f886630c5c27682bf0bd617c42f68c9108de0cc41008c0b0fca31e40a08a4099230c5c2f585f11462322e6058330947317042dc82ad0b4619ac2bc49d98bd60afc1f9850b0a22071402683fb07ee28dc605852313b228e40a88067191607ba047c08f05120a8c03981c5009a028431e871b0c8e01e46358a4b12fe3242525c5eb057e31ac287845d009a28d4637846f01d604840a08a4a992b0aa42cf4c9180f20afc6358289054601cc0e2804d014218f438d864713d608341768c6f191f31cc2cc4c7998f2269a639c04d1a6d31be51a8c5d136131ae2078413146928f6026825b800e018a021c0430121023e03c808f04b628fc4f3c41312fd023e51e808e84b70a241518073038a0134050863d0e361a8c31d872b0ce6193431c87290d6a188417b8079057e17ac66889e70cea0dc41e483ad079a1174685825b0a1e09ac0548413011a2602633c2ad193928f614482a300e6071402680a10c7a1c6c351863b0e5619cc32686390e521ad417b807919a2279c15f804d0bd619d41b883ad08ba0974287820d082627e24f3c2bf009a17ac4f38a2b880a104c5234675809a17ac1b88ce108350a260e2807900e617ac2f682890756102c1e183c7079200a41a08a2b147a34ec133826b180e0fdc5168d270cea00d46638082947b17ac20582bf0a160f0c1d58c8f07ee10845024a2b8bd6102c1e38341062e01345158cb31a76335c6814a33809a0dc2515c5eb08160f1c19a83ab009a323c51586a30e3618f405082991a723412515c2bf009a17ac4f349eb857e01342f589ef18ba103c4cd850f01d611742378121028227d24f3c50f08ba0dc2335c5eb0be2103c287850b016e11bc07080dd0a690a2603c866b057e282c51f8cb313f20a244f38cfa8513282c65989f9062e335c0e28073057e013405086390c7a1ca438d86210d460a2451a89e798ba0bb44d84289867a0afc02685eb0bda0dc4031845d005e00cc287898113ce02d414449e58c721ca43108a0b196627e415f85ed199a0a9c66f82690262008401282ed024e26c2335c4130cd625fe15b859e8cd70afc209897f114619ac51589e5145e28041fa8d33146127961b783fb07ee280c6998a3691470a7c15289ea8cd70afc20981c500e60134050863d0e361a8c33588a3146628044f282b319b928ce2098a2b98ba2844514c9e9142b0bb44ce4a118566167a4f2c04d0bda27bc50082b318d5228e2f582bf0826143c22e804d1146278e1b78a031a66278a4bfc41312a70ab42cf40e981ba02da03cc07901d2293a143c2a7050d185615f85ed03f30aac19040e983f201e4074897f0c3e071c03989e5055218544f282a912a527964f282a31422254a211c423016d254e62282a3009a028431e871b0d4618e439486b50c5a17ac6168a35142e254c2f58d27148e09c42008d150ab9284615f896f188a0134050863d0e361a8c31c87290d6a17ac6168a3512a6291a4bfc07901d225fc2f580b5078e0cd414c8c2d188a071c039804d142227940504a118c7a1c6c3518c45009a28d427a837092ff01e44bf861e92df17ac4b7497f80f203a40fc81c700e60bdc4bf89e58176031c693497f93f2083415185eb188a013405086390c7618f4394872b0e36188435a86730d46095c4bf8a170cea09c41a0898107be0f124bfc5eb185a28d462282bf12a6291c4b7c40101c232941e34953809a17ac27a84f106e2106c19a83c9078907e603c81f90c3f0024512460f857e187a0fcc0e903f202d414c860f054e254c30ac0c5018e25d430a8a1292a701e42f580e9078e0d0462281c700e601346814675809a32e4516460f80f2282a0fcc0e900f2183c69181f88c1f0afc2f680b9018a02ec0638d2504d2008405b840114260a1c4be41f980f20c5c66b80e9188a071c039804d014218e4394862d03f11576017808283f301cc15f85eb0bda282c132826904d600a410883c513ce0f240fc803301062602074c0791a0d023e17289f080f301cc02685eb00f2023c0748c2d081a34ec1e38a3314120d0451580350aba290c30a897f017634e414c82ad056e28544fb8271041a095c03186250ce91576039804d018e0fdc2cf8299057228840e28cf281d3023c03c8073009a28ec07484070aba0a6415682b705720acc50a89f714422824062820d038a183c5198953075e25ba4a9c04d014218e4394838b0c423402307c3fb0c82157c526455d9a7a03a227bc0c507f631ba074c08f147601cc0268a43018e0fd407480b505320adc15c82b313ee2884504820d038a081a074c0e90b3d13461fa804d18cd0bae026837281d3023c51d8a43057e17b4648808f082228cc19e83f5018e01cc02681c501d2282415180a10c7a1c6c351837302eb156c2cd40e9809a17b4659826913ee08441528cf113c9023e03981c7011e0a6415682b7057203a468b8a0d13da13dc51140e981d2105c04782b3056e0ab414c80b509a2134c0e3807900e617ac1758c2d0c2a0f1c19a855d12ea01342cc855b0c1e05d44f7460f809a0ffc307895292eb031405d897492a70134653455d89a6071c039804d1a4a323c05d802f07fe33ca175c2b3056e0ab414c804d12a6280c50889f1018a083451e84f7145e0e2c514803500c6188439486670ce231a412b855d05d609bc60244f7818a0ffc2af8c6e82eb08342cc855b09ee) (q (ReplayFast.packedGroup 6 0x25ec4d8426580e6071402689e5014105e60bc82650aba0f94316c9530c3d15762f583f907ea315a1f2c265075f254c66b8073038a0a1e02680a10c761cac32686390e5218840e2807900e601344f282f702fe000c031426582f2099450c84110c3d09961f9817900f201cc02681c504ca335c05082870c761cac355864d038a0fcc054807900e6301c4f283b305ee0f241e583cd02f628b44c08197008a022a143c6390e52188451e4265838a0fcc05a80730bda10342088a2f13de0a9405086390c761ca4395862d0c9a19cc35583350766001c6688a01050e09944bc826b01050cd615280a900e60f241e583cd144e25e41438045140233a4046417986de05e4104861f06de05e41048cd707ee01e4039816b057e01342f581c5014218ec31e872b0e361934351825108ba0cd406e83af078e008c01380b7054e04bc3ef43af8c7a1c6c35183f71a120bac4fc855f14a10cd61b7820904bb105c2f8853300f217ac2f68a4f13be279428b88bc84a30dc419a833d115a28fa0bcc179144227b40e3861f07ee01e4039804d081a286c19e825109a2157c51142518d421a8c395871b0d5618f41d980a1079a0a844bb828713f905e61fb8073057e01340e2825119ae028431c863b0e521cac310864d075e1174694817907ca09720bcc0af00f20afc0bc43af8c7a1c6c351863b0e5619340e283f700f201cc026825b86e200440bf82f713c909460e280b5015e0fdc03982bf009a17b4128825b08ba0ebc05082a3054a27dc4f4846708be09a44cd89f5004a057409443af84b61174128840d07ee0dbc20b82bf00ba18ec31e872b0e361934351808f05d607ac12e815d074d0976057812c84b710340e280b507ee01cc02685ed04b6028415182a513c627a419e828704ca0dc44b8826b0d520f3431b855c84b7013431d863d0e561c6c32686a3011e0dc2128c40d038a0fdc20b807900e601342f585f10be614cc12880a105460a944f189f713d2273c143851707da25c41e688dc84a3103405783f700f20afc026863b0c7a1cac38d864d0d46023c1b882eb08ba05e40f5c1eb0abe27dc233899a83d7293423389ae82f304bc0e280b500e617b401280e501e209a40bf817905ee3442047c1c500f201cc008833d02fe0bdc4f14079857e01e404781eb0172030c06280c71466274c155832313b6101435b41eb83d6097412881eb04b619d40478a1918de289212ec1eb1472096c2f58079057e19d4285850f011e275c12e80e1141d09762f88a3108de14d20f5c675011e187c6968079011e19d42f582bf0a1e142c51c895304b6144422e807300ba27b450c8a1d141a319c5198c2d18ba28446058c9912ba06ec50d89a113fa287c1d780eb041a312432286490e521c1c32e867703d605c412e4a39811e28e430f4873814221cc0904a398cea34d4047867504b617ac6968a19143e30b41fa8a1a943f096c03c85eb057e19d4287808f00e6013450c8c5d08de268450f81c30282184212dc675011e28e4047825b0c3d28ce2f58c5884b719d41b78a3318f2096c1fd80790bd60afc285808f19060ae450e8a1b191b10841e14c8386de327a63cc5c10b720a6464e4c67943a148c50f425b94660dbc03c85eb057e19d4287845d00e6013463380a10c7218f4394871b0c421a8c12d837098cf023c03c85eb0376327c15c8c59943a302c4ea4a338cea023c5198a3992fe187a519c5eb00f20afc33a850f08ba023c30f83f7009a167c14c82b9056627f44f6820d12b60dc419a833d115a286a4adc6a70dae19b44ad823293d717b40dd832113a9275e2f58c0b06462872456c5eb078d1ade45680b68ceb023c03c86318826187a0b7c02f067a0f3404086310c5e1c6c39586a30d6e19d2047c079057e17ac04780b90186031406389d302de27ac5078a331816275c4e78c5d05da2662519c4ed18f20bb44f949eb880a103c518416f80f2023c06180c7018a274c05c82bf02de27ac507c059055202da4f5c36f0bd6082462c49d38bd6274c6058a128d6b25f41438a048513282c1438980841317042dc8c6682df023c0638a2b00f1023e03c828905460bdc04783ab081605bc104867192fe301a104c5eb00f2102c1e38341185a289c4a882bf066a008c1e183c9075613b403989ef0d6a28e4507820d006a013403186210c461ca439586670ce21a74119825d04ae0d6429e826f0afa082235ac3ab180d05be0b78079011e102c1fb86b512fe17ac20582bf0a160f0c21089d985ca27ca35ac5eb00f2102c15f850b08370f0c2108a4682df17ac03c82bf011e102c28585110a1e11741e38341066a0f0c1e48c2d05120a8c0e28073009a028431c863d0e521c6c31686b50d46191c5198a27006a05bc4f58331141e106c641827101050cc62f583c70682008c1e185f3055225bc05b80d307e105be04785eb00f2102c1e38341185a0afc28583c307920cd4287845d05120a8c03981c5009a028431c87290d6a18f438d86a31466289c01a863b0e56182c3168511041a00540b7841b1919023e03c82bf011e0fcc4ec8331145e31744c28a3f18df0adc66a4985934a0bb44f8433180f20a2404789d90bd60afc1f9850b0a22143c17b81c500ba0fd41d7833112fe33ec5258a4718ba11bc3bcc64518161ca44ef89850cba07ba198c5ed0ef217ac15f83f30a16143c1988a3918de) (ReplayFast.packedGroup 6 0x104c208840d00d617ac2dc85ed0b8607ac4e18a3b18a62694128c49308ce0c6445c41eb83d632cc02e841302ea0fcc057825b04ba0ab415f804d0bd617b41288c53032a009407280f30472156c26880790d4a0a8c3838a09133a262c32484671a1909460f58cb300ba104c0ba83f304b6097415689b9054605ca0f5c05d081a07ac4f88251138507ae02e841302ea0fcc15682bf0bd617b41448c53032a009413481eb05460a944f441eb867a01dc12d825d009a01e4050863d0e361a8c0f5837085130174209817507e6096c12e89b7054a01e4074c55f139501ae12d825d055a017415f85eb0bda03a44de8c4b032a007c079833100ba20a44de85eb0bda0afc0ca80f3131a04d4656806b009a0fcc20684130822286c510828914310ec66258195003e03cc198c331016d03a6156825b04ba03a42cf425d80ba0afc06180bb018e276c4be83b5138903a602e841302ea104420683f301d20a8c03a825b055a0afc02685eb0bda028431c863d0e521c6c3108647075e09744e280ed18a606544d380e501e6119c6868992875f017415f804d0bd617b44e08c53032a268c079898f05d700c4687425d80ba0afc02685eb0bda05cc4e18a3b18a606544d280e501e6119c686899084a3314c04740e984b60ab402e82bf0bd617b412e8251196628144dc80e91896065407982eb141e0cc606980dd036d0bae02e89b918a626742f585ed057e0654079898b026a00c4035804d081a104c208825714120824144c3b100c3119c0308371050f05f4310425b880e254a128c2ad0b3e0974156805d081a104c208825b0412095c0ba82a504a1097605d80c70d69094603b83f3055a017402680a10c7a1c6c3518173138a03b41288c5318ca269a104c05d057e17ac2f689c10412280212dc05d057e17ac2f689b7041227a212bc05d057e17ac2f689c314060826631819482eb07240e689ad18a627220b9c17500f3013403b861309a1017615f805d01720314063807902e6284c00482b9080e1ada0b9c61500f301740628173142e05cc30f820905ee0afc03c805d018e05cc52380b904ae17b42f58a0f080617042dc85f10be608ec2ab8a510ae6179445f88c10afe231212bc1730c3e05cc12ac2e513f1082602e80c502e6285c02e80bb051205ce0b9840712a632da0bdc2930d4105ce02e80c7018a171450989c713b2287202ec05d0012017415c860e80bb017465b408f85da269202ec2bf00ba0164154808f07e603a40b9859f188a0afc527866b0ab905ce07483f305520dbc1fd817312de254c67d4173866228da074c3f307ee0fd46038c6f066228ba047c05d05520afc04780e9038a27ac19189d702e503be3188407082228c2074c05d05520afc2f6832100ba0aa404780e90b3e016415f80b701c2291a076c413080e290a074c08f00ba32cc03c804d01d2346c077861e81d301cc2f585ed081a101c51b8a1d12aa03b4502408f80ba0aa402c82bf011e05ec0e280e913d505ee02e82a9057e17b4190808f00ba0aa4039804d02f63474050863d0e36191c104897f1496293a0bdc08f00ba32cc039804d041205ec68d80a10c3e18f438d86a30c761cac326807900e60afc02685eb149e143c22e825a841301746598073009a082468d80a10c3e023c02e82a900b20afc07484ed04b90826047817b992a0172047c05d05520afc2f68321011d05e649a84f31235023e0478179038a187a0bcc08f0c3e0174659808f1a3603be0398286811f0174659807900e601342f585ed082610342088173011e28644a88a01145e03b617b82a3118602842c3863b0e561934339817b02fe003c07780ed19fa095a0b9c1c5038e2882047c41300ba32cc039804d011e02840bc8073009a023c050840d00ba0aa40b982a31436166c19e807900e601342ad84d10d3e1a84394872b0c4219343558063076e000c12a817e82e701746598073009a023c050840d082e0aa44fe81730b3632cc026855b09a21a7c394862100ce018c0a7813f02aa0524016802f006a08244ce8a07131625cc4ff81af08a2304a047c40d00ba0aa40ba808e8413275415189d082f328841518a08811f18f438d86a30c761cac32684d105d6023c50d405d857e17b40fc805d0c5a05e402e8a1d080e187a02ec179057e17ac0e283af07e60f94287850b0412144420d855d18ba11bc02e85eb148e1de4525455d8bd60fcc15f850b19f63234518441b8bd60fcc15f850b06de106c67d43e587ca311452743e587e6254a1d7c3e5075d0cd6070833487cb05e41f28cd70ab918c651a8403148d15764fc81c500e60134050863b0e5619cc32680790bd617b44ab8a4713ca100451f82f7041a230c0bd817f04ae161c07780ed19f90f960e2817900e601342068407082228dc4f98a31067a0a94050863d0e361a8c1b982518abe29120bcc25102f218c431642658d421cac355425182f20afc12883f307ee0fd41048c0684a307140bc8073057e01342f582650a1e11741048cd7014218f438d86a30c8e09445254335854e02da128c04d04a1082610482ad00b619aa132c1790826335c4fc8073038a0134050863b0e561aac33986390e521884209840f081602bc03c8265145e0cd451e83b284cb01cc0e2804d014218f438d86a30c761cac32686390e52188403c82bf04ca0bdc0bf80e50022000c075837100c2)))) (q (q (ReplayFast.packedGroup 6 0x20e62f808280f301e407782e505ce266a096c0d9016d03be4f682e9134103b620880b680f301e412a861e81d301744b3407980ae0ab40b680dd00f1023e02b812c80f302dc15685c10b72104464b406b816a0c82030c4131a59017602e8ca90bda0afc190805d80ba0afc2f585ed00d626f40ca802700c2286c1e3840d0c3d018602e806b105226f42f585ed057e0654079898d026a01841038cad00ee01e44f68cb3076e187c04780990396279c5104099809a192a047c3f307f631bc50c407980ee01740358829137a17ac2f682bf032a03cc4c681351896065c0308207195a3204311872b0c5e01e40e581bd1442275451983b512ee0f34040407980c201ac506805d105226f42f585ed057e0654079898d026a081c64086210e52191431c829d00ee039402680a102420fcc1fe845d0a1e2882035c06100ba17ac03c8c2d011e32cc1db809900d605d420580e904b501ae2f582bf0bda03b40358195040e009c07983c707e6013450589b106622652076c05d01d3314c4e64099881a25fa047c06100f2228c04780ed114601ac047c5eb185a017415f804d081a34ec45680270682185c4df89bb138226dc4dc8035018a018c31087290cce03a4634407980f201ac629825100f2023c659806b0bd617b415f819501e601841038c531a0a026402680ef134a26445018031026a01d40a280a107e619c20a2c04d0c1903be03c808f196601ac2f585ed057e06540798061040e314c682804d0be201dc07780a107fa0fd45278c8b148d03be4d886390e52188402682eb1329026603c8061011e32cc0358c53040e094403585eb0bda0afc0ca80f318a634141b78cfb009a026407783af140503be2f585ed057e06540728c531a0a0dbc02685b90b8601dc4d880a10c7a1c6c32380ef0a1e142c22e848f0a4a051409040ef9a0a013403b80a10c721ca432e8c53136217ac2f682bf032a03cc6258197145605bc4c381e90411026603585eb0bda0afc0ca80f301ca314c1b78cfb009a026403b80a10c7a1c6c32389b11a5234344ca4099809a280c4d28991147601d409a846710e5023e12b807980f225fc077807900c2017415f85eb0bda05cc6298c4b032a065c079859f0566023c04c81c9037e05d412d899f130626744cc850f08de00c41da89a912da052c1388cc8811f018403c80ef02e6314c15f82070bd617b40ca80f30b3e0acc07288a3009a07ac287845d011e27a44cd898913e201d409a81210c8a192439487070c4218fc12e80a0811f01e42cc80790bd60afc0f5806101de05cc62982070bda0654079859f0566228c026855b142a31a403a820d0cda31cc36b8629011e097603085eb0be20fd464583b083d7018403c80ef02e6314c15f82070bd617b40ca80f30b3e0acc451804d03d627a4655899b131227dc03a81351912192a0f5c06100f203bc0b98c53040e167c15988a3142a1664047820d00ea31cc1fe81ea82e7228c02e82bf0bd6270c4e089b702e6143c24182ed132d05ce02e8a111372083403b89bb018a05d44e48c4f191d03be03c897f00f20dbc0778c5304b601841038c83056605cc4c2425b80ba0afc2f585b90b8607240df81751332143c2858525091d081e15f80c3018a31844ba4173867a0fec03b88a30bd617b415f819501e60394629804d014218e431d863d0e521cac38d86210c16191c0b98207133626246438d0c840f17ac2f682bf032a03cc0728c53009a083400a803105da260a0b9c5eb0bda0afc0ca80f318a6262c4ce825b13d103be03c805d138625fc19e83fb00c201744dd829f136e320c15989b9041a03bc2f582bf0a1e1174026895b06e103be02e89b719060acc4dc820d07f601dc14f80c5009a05d4103407980c2017415f804d0bd617b405a83f3080e104c208825d02ea03bc6298195004a03cc13483b700f228bc4d1898f00ee0a2203cc0610bda02d42f582bf01de06540128269076e03cc629805d082605d420380af02e608e42ad8078876f336467689fa80f301e45028a37142601d427b41738bda02d42f582bf00c203bc0ca802504d203cc629805d082605d4203825d07e601344518a2900ea028431c87290c420ec40b989f1134a096c4c843b184ba27cc4d3899304b704d4640417387e60184451805d082605d4203825d016a05ca077c05d082605d4203825d08220fcc05a89bb138627144e0829f02e50186030861f00c20afc07783b7055201ac2f585ed076103be12d83b701de02d4057806100d617ac2f682bf032a009411c85c10b720dbc2b9425b816a02bc03082bf0bd617042dc85ed04b631ac1db806b032a009411c83e5185a15ca1f2c417070610521dbc06104af03b40354079818e0fcc05a804d00f2095c1d7c9a513220cc603a8289806204d4325425b8b72018403580ed015e17ac2f682bf032a00942e0836f016a15cc11c4251839226c2076cc5301d908264ef83b5130107ae17689ac81db29044d8406b80ba2732030c05d057e17ac2f682ad04b6097403589bd1896065400f80f30662017441489bd0bd617b415f819501e6263409a8cad009a0fcc20684130822286c5108a19067a0182035c2ad0b3e01ac12d805d0bd616e42f685c30826104410481eb138a03b46298251134d082602e841302ea10441f9825b04ba0ab4026820900ea0a8c05086390e5218841d741eb80ba) (q (ReplayFast.packedGroup 6 0x1aba112c6c30c721afc309825f0f12128c0f6851b09da04141ef88bf0f361d1c039807700e2043c3b181a706220c4c1ea87770ee61df46128225077a0ed21efc8bf0f3610a421d844d0f2a096427983de84bf07b412f84350866136c3cd87950d9a13c424e83df8db6146a12fc25f02321d8c0f3873487a7061c20a425f83da0414039807107be01dc03886570c72184c3718521092a310c229877d06a60f4a0f6c1ed0f12097c254873487bf0684461425f83da1e243a3807100ea191c462879b11ba13b427985170f2a097c21a8415076a0124228834101e600ac1ef8ad7159a084c2b68ad5060a2b8c0ab82ed15890f7e1a08049035a0f7c04580a90781097e3a3807300ee01c403a84ab04bd23760f6878902321d8c46e89538db225465fb85f891bb1dbc39a48c580e601dc27884d909c318c43a285f884bf2ea45e38ae516b2114c02080f3035a13845f98bf50326097c623464783da1e2420b83530c8e0e7c229851100ee10d41a484330f36141410384f108122f6a323c1ed0f1212ac3ca84f309861d74323876f118704643b1464786a607b43c486db0d9a191c26d8452905313c426c44db80e601dc214843509b5191e36c8bf703da1e24255879509e617e20f6c10500ee01d425181ed0c8e1b6a0f6c82903d9230603783a8917f01cc03b86a7117b10b445cc6cf115b1af42264829820a20a2451c6470e3d20a628b84a30e721f7e39f85f88e7301dc03a864784b21bf422685b10b1e1eca0f6c4a3020a01cc03880750a3a13b427884f30f361e5421d87df03da1c7c323868d04b2069c22687630b6a0bfc39c841483db128c08285cf00e601c42f08829034e1d8c20a81ad03da0d962c187ac83db07b420b85f508321df41b283f0905318e42c347df8e7a1d8c18883130eee1dcc3bcc22918491cf608782ef0eb907b62f584190b061df40f687ac8e73061c3bb44db89b61e6a39bc30f06261ddc0c387628e6b04543ae473393661782398c2cf060d1cbe10882628e5b16443d987150f591c6e03b80710e351cae61287768e2b01dc03a87148e53178439086fe8e470b14196471b88320f5238ac53b0b1d1a9e21684da8aab0ac41828cbe801701443538c6d0aaa31c400582328e2331fc3504707818e02ec0628ada8e030cf437dc3730df30a1c03146f5818a018a379c03506e61bbe1438cda8dd700f4045428981f20a22280c5010dd310ec1da44dd89ba2fd2370c0a9014e167a36fc0ff059e0632239c127025e11cc0b4456d81e6073c0d4818c832306340c881010769159e01380f501ee081c2b3856d0b990a363b5828d0d6d1b5e1f186b68dab00cc032405f8376017a369c40f040d1b2666d8cc701011b060ef81268d6f0ca42fb416d80ae05b235ac0bb005e336a359c31f016d07a60f4807e8d630aac0f080ee8d27078434946ab864a17da354c11d01ea0b6a351c4ab0866310a34fc33706e11a763108cf48d3303c409742eb83ba015c175405f805e066c02f46898d120bea34ac4130d0d1a4e15c8c1a8d17101428646898d1613a2343c2b90b411a060858223005519f619f82068cf70bcc190467783ba03c40934675857203b2339c0fb05b907a631985c303d119c60a48cda8cdb037c1024343868a0d0c2e64327864e17da335c55d0ccf18dc28d4661817e00dc13c866084a301040d782508cc704c467a4067809a019a330c0710d01020e03880828c83014432044f780ee13da304c0530c1119460de8650844b0444112465d80ea33121fec3fd18c9196e2f68c30826b016c09a4659837a3122031c04d00c5019602680648aa317442a8417780e605da0bfc07302fd0dd6029837486e7014c1b9407f80e201fa1b8c05306e10de6029837886ef014c1bb423380a208ca090c04f02410ece03b83b2810301c4040444f8ba6113a226c5d30899112e2e9844a8aa717442a9454d8ba215322a7c5d10a9d195639186f28c9b1c8c36446498e461ba2275c73109d5191e39886548c8b1c6c37c463f8e5233e231ec6990d2518ee34c867c8c731a6432d46378dc21b7a318c6e10da518be37086c08c5b1b84359461f8dc2196230bc7110e01185638886f48c271c44358460f8e221baa271c73d09c5183639e86fa8c171cf437745f38dae1a2218ac707062917be38386d48bc71c1c34345c38e0e198200ac72b00291706395869c8b6f1cac33145878e7217ba2aec7370bdd13ae39785ee89d31cb42f744e78e6a17ba272c7330bdd138e38a85b6862b1a5418a40158c16005202fc0c3009a017a20dc05917f508e602c8238861317b418444158bd613921f2c5eb09cd0ede2f584e8876b17ac271412780ae049a097c057025d04ae02b812a8253015c09443078bda0c1a1d8c5eb09d50ebe02c8bf080bb01744b1438980ba2582198c05d12c90bae15c8c9a83db16442fb405f9996017a0abc1d100ae055c0f642bf8e2219ea128c0d10116022412882048513015c0e8815b024d09762ca829084b712dc2eb85e284af0a7c12ac0c9058109463028bfc80cf0314033420983aa1494102420780b60e220f5c50b0a1a10ec274417580ba2564174895e82e701e41558cba82df009c1b64079996e278403c416d83a202da0a5c385091d028631f80a080f332dc0a580790c3d052e12a807999ca01e20a2c4c70a6904d60708403016d03be0708405016d) (ReplayFast.packedGroup 6 0x1b3466142f78a3e0bdc34d463388d230ec225460980b6016429f857885ef1b1436c41778c4e1a94690837080ff1824119400f85ee09c403f81770006003c31a407f8ca60b1c33c86330cba001403f499d89a605fa31ac29b0c6906ae06881ab0111266e21e8999869e17324cbc4e70c2e1622368c6170da11c6616681710e31265629d854c81d7074c075499189e226442d88589132731542fc499189e213844c6498f836606c4020808c931b13c426a498b8a761b943068588931314f42c4498786be0dac015416f803205ba4c2c32d057a16a24c1c6490e1926062ea896692ff08a4147497d862613aa4bdc06f049525e6100832e92ef2ce41728b2a92bf174c166895e92eb14e42e88c0492e725cc56183cb157d25ce1e683cf167925c659a82e9171525be301832e92db047c58f814f14e1259e30185e492cb1c0c28e496384020cca4b0cbf70bf518b618c862c92bf0c6410d495d86aa15324adc6c50d352566188895782e2161c31e8ca292ab14ec2a748dd894a2316216844c918710ac24d844c8d1f139c30d85a685ff094c17f858b0c2e1a3a387c70f09cd1c06273860f0a9918a61fd870084370c3c10d45f38be618a245fc157065d22b627884d6914710ec1db461d8c3a113244cc8ad09c91cce2e78732912b0674566468989d6226210dc2530d11086610c821b0b9921ce2e6821b06191ede292850c8f67038421347ad854a0734638411182220b823d1c7a30a2614645b547a3979a145c5b4479b81ba1e560e980b68f1303740ea80b68efb0a9c14287778422098239ec0570e791dce29d85508ec716a43aec61b0e491bbe377837082832acc0a08a9a8e8f225426b473d80b6122a396c0df01a22ac2395c3f70df20dda31ac27100fe18d466047058ae208e2381c6370ab903ae15880b681cf039c0758a9c8d77013c439404b809600aa31dc1d701f204ba318c0d3011918b61298ba68c3f2fe42fe44c989920cca2f4c45b0a8313cc4a886b889b7132c60c44bd89e609f425e8317136913263588534897b125c2f444b385ce2c92256c5390a9d116e215849708990f5e2b2860b0dc909f6215827c87ab147431b874484fb125c65e844d0d7a1d020f6c22905b5069608782dc834310ec20a413381e60632038c07100e607b43db81330ec60f5438286170c721d0c0d283110eee180c16782dd020a06840f2858d065d06961ea8703034a0f5438187050c7201cc03881330ec6069c082862d0c2e0f5c27385d30f11069630f807102661d8c03981a5034e07b43db845b04fa1e8a22dc1330ec607b43db84bd09921e24083875c84fb079c26d413384fa1e8c0f687b70c0204cc3a3872c84fb01dc039827d0f3620a4368861707a90f5e03b807108b60d4c1b183d70ef904ce13e879b03da1edc0398077092a180c25987a309e220a431886cd0e8a1b6c28e81e502661e2425687950d7632f2099c4f1092a01dc03988290d9a1b6c28e86cf0c9a07b43db842d117e04cc25b8794826712540f687b708d204cc26d44b383da1edc13e879b0c0601cc03b81fd096612f43ca878909ea1a9c31887450d7617f226dc4cb0eb909f60f687b70bd609f42a0427f886a310a13ec07100ea17d426d87ad0b260f543b987050c2e18ec3a1873904fe09f4187821d0e551ce615e871b865a163618b85fa89b701dc03a84db0b2a1ecc3be858d0e0618b40f687b700ee01c438d83d70f460d4c1aa8789098a1cde21a845289b71dcc26d830f0eee1abe0c38657859e184e32d8c2489b717445ff87730bea136c039807100ea0a0413f821d057a0b6c199832d184a0b440d781a906762b2226dc5eb03da1edc26d85418c0617da26dc5410cae1e8c26d871b0f5a1df42e886128caf15040f687b700ee01c403a87b30b1a185c35787890ba6184c273877d0cae0f5c3b983550b261eb2357c4c506c9150603b80750a821aba39ac0d5084d1cb60fe85350a620ccc358832e8dff192437f471589ce186c2d646e38b76155a361c62f0ab9184e2ca872d0ee6185c32b84e686cb10d422a41ed8f66184c3d687150dfe192429d81ed06ca153c10e82e086cb184c1b246bf84b21b9c2a685b108950f5603b807507a9195e18781ff0eed136e03b80750b221df43d9871b09b61632323c43308ad184e0f6858f845a0b821efc6050a59097e25d845283db07b43d183df04be1cf43b183110eee136630284298bda17da12fc25f0f3604142e7807300ee01c426c43df84be1e6c0f687a3020a173c039807700e20f7c3b9842909b313a42ae86cb0c3e1a9c0d388c30f1110a6189873d0ec50f7e2fa807300ee01d42c987b30f5a16342c186ff0e061bf439086310e161364276842884bf0f7c0f6825f0f450f7e2e7807700ea0f7c27485418c1a0f521efc5f507be07b43d1807700ea1ecc2c686ff0c2e1bf439087430e1617e427684150852160c3d685930e6e1dca214c5a70bc2105c24a852c87bf041403b8075085210d421d87890f2a126422686bf0c2e0f562c687b284bf17ac2844227862e089630281fd065d07b612f8789094604140f687390db507b6082825f0f12128c03b80751146097c3c484a303da146c276810507be22fc3cd85e105de1d74112844d089e16c41a983d50b061eb408881090e8e00ac2a082270ab10f561da807700e201d41de87b30efa0f542c784db8c1a))) (q (ReplayFast.packedGroup 6 0x165a3a0c4f10bfa1cfc3a086cd0c9a28ec5214a098c060ccc15e832f062e23fe2788991075617fc51f85ab0e7e105c3738a0907d512f6357860314b60b3c32b82db05ba06040d6821d020a04640d48429065e0ccc18b831d057a12f45618596897b246c25e88fe958714ec56285ff147e1cfc2d586e70dfa105c5614ac58a7613cc3c685fb08461cfc37386fd15871dcc2c4835307560faa4a9c61318aa17fa439c105043a0b7a37fc21d05b509de29d85a904de09dc37f86128ffb254c28e46d189e213cc3fe46138a76162a1e9c5ed10e62842185c18707a60edc1858a3689df061c3094469823e10bc2778cc3143a11a2211c41d08451a9e35386d10b1103b602d80ec957f08746124a8f8fea047c4784a8b8ba2279a540c0a90a1929863d983a694bb06b416e4a5b859e22a2522ca4511b90f0e20583c294b308b42ac4a5188020f0a367c4f1085a0b3c2518a4b0d9e1d04527c8ad0bfa05ac18b89ba94971af45254a4d87560d4c1f44a4b948a1132523c6cb09ad291608282dc808b28e402281b4948723d43fc842f09de1a6a1b5c36b0ab129062df85e4947f25443844a3d930e156251dc42d09ad28e60d881b501a20232456c42d115928de205850c946b015c02a81649467015402c8248946314f42c54a2f8af215cc11b859e945b046416e4a2b862e0caa514c1191451289e02a805b014602bc5134a2988b2172c16e4a27884e0e8a0c2c2d50056061450842d585aa0b5c01549d9985a0f0c4ec849293c327841f742a7854e098a512c3410781270621989c08c6b13cc24e86350bf1288e4a884e8861702c40f0830a944308f42bb4a1f8b8e15d250ec64d0d9d286e093849294330bbc3ec49db89e2276a50bc4f31325285629e894a81a7034c0444a1389ea13c44924a11861a30bc1844a0d98021782505c4f5123d28261a98772940f17642e64a05885e22124c9c99313111afe1aa86be940701bc1d34a0188ce2ad24f8c577047e0e8a376c9f10dd927fe1b7856293fb105c0cf4999869a26624fdc4990946247a4fcc495183127de20680b693eb16f420a428180fa0a024f9c4010a5927c6317844e8d871b0c22749ef8bb215ca4f6c3010b9927ae1a38409078127a624c885293cf14ec60f854e932f14ec4cb49e595d22b842d28af493c7055c24547298e5226224f0c3c708020fc24efc51d186617824edc4f3122d2766059812693af10f401549d5887e00aa4e9c5810bc127462e385bb0911273e2c085e6931b160c2d447018a7215f438048bd917a26324bbc11f12ed23b627884f311d92636216898c939b10fc2e649cb89ea2482289c94909e224fa224c4490a2501fe03f81669193272446447ef8c2e1eb63a185fa8e53160439446ff8dfe153a3d1c49d0fdd144e5828b090a2e2c32224c4950f5a144c28c87a308922c1a3d6c7ad179214545b3499d8e4217823d6c44916161454581400f853e003a239c1df08e51a0611586808ce703c433943d78afa0f5a0bbc0c702ed0bfe18782fe8e5701443d64671818e1caa2b3c4110acd00c601886708f37071c4ce42ab85561e6a3dbc1d50f6d0ff602983fc934b076c4d2450783ba141a4e4c57d09591c1615b87048c03180460749c78bda02b4055832100f113760ed84dc855f0abc60149c5830e0f9228dc4190a350a065ff8280938713b42fc49c18956114a4dfc70b0b5126f62e4857893770b3c18449b9866e0dd203fc08f0d3205a2002c00500fd26de20988cd83c2142a44ac5830b0223320ccc199112a2d520a6c14d14b5239e256854f0a76239a4dac91106aa23a24c1c553130616a2375c0cf0dd526ce21a84149363076c09949af8a8a00aa4d6c4a30e6526a618683208c0f084c30349a58816137c28549a38ae61764097459b841e08e22ccc599016a166a1ebc53907ae12b20bfcc0d02fd1e06530813f15fd127e24d849f0942241a381c7030f0612743c04703894612643c741e98eae016c02b849709461d4c3af848b09da0bda0cfc7030a4102f605e81e88333067c0cc8aca933f072c3a6c46702411c4602d80590bb215e2333c1390186199a37dc2a118e91b2609e81bd03dd0f3e54783cf14b1199e0cd86668af7171c2dd848e8aef15ec2dd85768ccf00bc36443b3867a0eca002c013000a1bea17bc2f70c06268c2f285d5133e199c265875a8cf30d4c1d14359806a336c1ac85c10c4518ce02b80550e990206388808085ef180c4d182f7082e016c02a84b709820e8c1a989a3092a015c2f285d5133e269433c89a90c66157c09f8b508c671e1c3c9842b023e18ca4d4c05700aa269e1748a70934b016c02b8055151604fc5a149a385ee105c4d1444b8856112a4d1c05b00aa0e9a379c3370de5268602d80570866123a4cfc0af0156175c28642f785ee30624b8c14314c51d3628f874d028e1d5609d8a5a8e9b015c28f80550cbb298c09b8a5c8a3f053c0a4813f15ed0bde28f80ab015e12dc28684c1092a015c02a86670cba1e843c3879312da10ac0f282f68cf3016402b8055150204fc5934667815e02b402d80590ab616845cf8bd70abe2fba28fc4cb0a3d197605780ad00b601642ea859f0af5147e24a80af01561d5c30189670b7e175c3a9850d0a3e0c5c329c5fd0c6b199c3a2451f8eae02ac051805900ae25c418c874d06120cbc0b581e5040a147c0c386db0eaa) (q (ReplayFast.packedGroup 6 0x1e7c10e87a5092a13ba232c05900aa1194123822d0f3e092415e805b08c21e9c1748583131a2e44386846313391bbe116824689c70b2c271446588c21e9c3cc87030dde11940b082e50b1e0b743cf85bf0b9211843d3805b00b2015c02a82490af20c8c3d0857f166d1196381849500ae01540b18105022a1e0c215844d0c5e1c9c23087a700b201542f0858308ca091a381c4610f4e1c0c3ccc2ef0ead1c0e37784610f4e117402c805700aa059c0b2870305ca1e64599416580ae015408a81648f330c8c12446ef80b2015412384610f4e016402b8b290b061196116879e88c3118402c805708ca0bdc27688270f1e016c591845f164a132c3ab84c100aa299400f80170292053c57c8b1509ea04744b38799035227d2230c2f709da209c3c7846500b601642338461023e1bbc5c7446585d21192413c4b70e79119617b80af015a016c02c805700aa091c10e822d0f3e174417189671302175c3d085a10f1e14e44e48b4508ca209a30ec61d0bc12b361e589228ddf132c3ab4359866e0d620bbc60518b500462e88964800704e40bb8c270cb2004400186ee95970e1425c83a6959317442754107820e2262562c2d305b92b0e06f8c9a957f0c44275461f8c3e178252ec4f10bf9033e2de85bf020502fe067808c801f02fc00744b5896a15ea527c56f0b99284e0fe81b68a030ed41db850103b602da49bc1cf032923b650988ed126d13ee21e8350871313ec0d0424f849e0e224e6c5d91399291e5238ba315ba09d45be4a47948e09b413c8ad6948f2b441388b78948b084413347818f02052409b8a6e83af075c07c8126948707640ca491d832a076419748db923a236c4974a3f868200aa51dc05703ba03f44eb812e946f17242dd857b034a0b7424481df0216049a516ca37076d28760c1841494130cfc4f34a0581fa17324fcc10b0055279e16882d3005527662f083170c3d11b623c846d0b9923b6279891c8fff23b43ff48f9824e122a404c10f05c11ffe47784f511f11b46368880909ea1ffa07ac0f501ee17324e2c5d30cd51ace18e86b2935f005c011805500b60db41d24805881e0e9a3fcc7f90932129c4024885910a126425387ce910b221425087cc8ff323d425087f892db0df41d3495b8e5e1cc24a9c88d112e126c3ed4951885e0eb427a8431143a1352360c48f0d82122249ac63b0361248e29d858891ff10841d048db875a236a218c4f50861230e1c284b107490c2e258830a915b195c16d47638ec61782218c42f086121ce2cb85089053291c274414588420512406c42d14090b7e216842f11ed0b5e2be8276830b0b3c16f818514b60b5c4a281a50d5f0bbc4084185859e28b43578a5b05be06140d2880d05de1b3c3fa4815893a23c2406c2ef10150616167818485bf0b3c16f47f19186178236cc3c313b11b2e1c385728d7302340d945458bb21734184c543135d08d62a282350af10b7e516818505be1ae40d282ef1029061e0c383088d73061416f86b9034a245c44384a70fa51ae60c282db043a13ba1b0c36108b1061651681848b6b16d426b46a785de1f32277c5830e8d138624e84a311090b7e516818505be1b3c27781a509c20bbc4064657844608ac01544e18946160c43942df830a069416f82ef0ff10b7e27781850b06138425482de89c306943f884f105b608744aa841d92a21b9216fc6ff0e8d06161678a5b05ae061448689450d5e24ec27881a5103a1b2c35c88dd020a138416f430b870a0e7a0c2c65706163094167865b02d60b5c3578937129214ec45287a70d4e09dc1d583ad0afa088c11588e1128e0b740c281ad0a860dfc1ad83eb06a210742de8a2e86170b3c16b8657034a1abc18587db113e1b2c35c8a448617195c35782cf034a0b5c185893f104613c425286cb0d721b6446e81470a391b2e2788bf70d96293a185c657059e0c2c2788c2509c3196c0b584e111590c2e16b86570d5e0b3c16e82cf034a203c61285ed020a20a4185891d0d7213cc215895a90531e7413b857d0d0224f421e8543140d195e16b89070d5e240427889130a76223432b8829062e1cc412685f918aa162a414c16b09e20b3c2e885fd18fa1cfc3668829075a235c4a9827304de297447f49178b0609da48ac06f0749230e35f871e90e72afc3a342778ba209dc27584e913ce1c2c30685a904da184a13bc2770e161b9c37e895504e6184a3a3c5e1180225523a0c4a709321ffa1ddc6e704b22554439844c8617116c46e891c85af1abc18582d714b624c430182cf187a195c48f82dd02d606a41dd44af92c21c22185c30b05ae0b3c3018c3d0cae248c16e816b030e06a449a83bb865e0c5c3a0430b987a0c2c30182d7059e12bc32b82dd02d6041408c81a9065e0c5c1dd874111de10b42fd873f04b227e42264741885e13d43a385fc877724542fd880911f21cfc12c88c28617061c18585d708760b3c1e9430b830e296c30184290616165c2e58c3906120c345088317063e0c741268021016e0eec4e284ed12a512f62768c7c85af30f425e860314b60b3c257865705ae0b6c16e816b030e04640d4850506660cbc12083170e82276c2fe873f0d9a28ec66188f08e83202c48b89db12d90f561ea85fc85af18ec095802505ae284225ec4bd0c06296c16784af0cae0b6c16e816b043a04640d481ad08520cbc18b87411412) (ReplayFast.packedGroup 6 0x146655182178ae22ae210ac20b054208ca001c0e11562029c1748aa300062c6411c400385d22a8c0538003155a085411c400381ba2a7c06c8a53027206f402680e1156202e4001846719be2ad43128b0115521a5455c42158172036452980e11562037454f82e91546085410b8029027202a44b5820708d62acc66f85190c4e170c3644b1992d60fd41fb83f9155e2ab455a847b0ecd2c360988139024e2a6a585c29b04da0b02584c45d08ce2b92583c17d08360ebc5568b058ab60dda581c2e9154504b602a812c850f0dcc1438cf4960301d41518c70866b0a741508aa7066a2a9257fc4070a461432025c34300952be61b98af78abe2ada574c0330c512b960978a9a94031a4c5004ae3818e018a570c5a5154d2b765548adb85ce2a6a56bc5a5154e08fc55182e506462aa256ac75515552b461748a9a8f830bb454d47bf8f7e1f0425187c894f3011c08e4475894e12a4481446b88ea11ac2e6447b88f6120461f497192e229e409f8b1c92e305544b845918b36092a2abc5570b2122e611d832a8cbb053c09f8b188a3f309c313806489ab10b445c84d4831b03fc0c641478a3e051c32e4acd883214820cdc42b093211320ccc19903352a36187819e94df08f41d249978ba2265a535c5bf0b9215ca51ec97d0e7d26f62af8a8c8ab317242ac454b8b7e26f21fecaa10a962aaa0bdc3fd02f61e6a512c43b07612836013844103b70edc0ed83b493eb28344ca49f384520a424dfc61b131926c628b81c103dd268640b84190fd926760fe8530930b0b0c196408181821e3c1e6808092a7241425487f6925b128c2538812911b15f44884881824e21fe012823890cf07dc0b44865894e2002430c31906221a2242dc5fb18f62552429c0f5005521064d883b4906f0134027805314d50b061608cde817f160c433403d807a02fa415c0f301ee1052413c57d186d07ae0ef84050656149c60a81b5065a0f742f881ea8f5b24b4410849b12211cee1de83508c2f176411a8387005502ee05d80628b5f1eb430b85890bf616bc39d47a78ba613aa3d2cbe11726157c5e9419b95662c040cd8b0482a704ec0a7815314dd1d561ec87548583338c16047a1897611523aac4011449076e0ed818c828f051c0f2851f0ea91e7e31987488e230ba4388479983be30223c1c9411212128c4a5476788120d1c103473580160dcc2f2c00d002619022eac0f1025513f627e89f30769164e2c988830c06164c441865510fe17942ea857d1101164e2c985811101164e2c9858310fd1c5e4f3802b02120b72378c06f1595164e3b38592870f150c1c385788dd3160c3994613822a130c22b45938a7e22a411682d305a228f22abc5570fa6128c3e64591911a229425287da8aaf12a42538886888f22144a9431b895a1a4437383170e1626120e6c1cd088e155c2c9886510c217d418d82bd058a20ac37488410b22217c431857d0c2626fa374c3c90bea218418d82c50b2e19564b385bf11510c6e19683170bf61d0c18d885f12ce306412585bb073615622c9c55710c207342fa85cf0de2164c2c8882b10c6210429e8655057a0cb418b85fb0e7e1bf42c5826f0d11195629e85810b521d8c385870d0e121bf432a8bf71312158c2fc83ab075a117c276885b0dd2214a378c1cd088e17743784557930221942e781cd088e1c5c2c9855710551c5e0e6844713021bc6432885f0bea218c37885951056184c385873f0e722632309c6fd0c26094c61288368de3218c432885f0b0617d44208597058a0cb418b85fb0e7e1d0c37386fd0c361e0a223c21d045a217c38b821d045a217c2fa8447062e0cb415e86f0888f08b442f8583043a1e620e6c447045a217c114821d039a0af4378871790ca260443083d705ca1a42378c98d0b061c5c38541cd8e6a20ac43285830ba21e7c18b86f10dca183c30681cd106e0c3c273479f90ca160c3ccc5fb0e7e1c5e37386f192aa218a371c30f1591111e22382c510561b8c43285cf0aaf309441b8319061e1a22223c55710be1b8c43284470de21e6412146f190ca160c43282ef0f820b6c1708c250b9616fc082811510961bc4190850703c2076420a885b085a187424a8499091a214a378c32b02be092a223c6e310ca160c2e780a701621e7c1188237056a21841958539040a159416d82e10de2185416581150dce1c5c392884b0a9a111c4e9479f84861b8c432879985de01bc3e045578aae1724454471b8c2a1d0a371c71b10be1b8c4b3471b9302218429c857d0e360af42d4870d0e1219545fb856505ca17ea38dc98110c2180c18d87430e350c6e2be85390c2a15941188244839b1cc4126861310c503360e6831b01991cd64c0860310c20cb418b86918bf631ec4e440cd819a0fe462843dd87ba1cd226bc69109ad073e0e7818c8d3f0ffc34f478f87f60cf41b8478d817618a23c1c5a7159a26523b6c62719b51d865cb82e916951d5e02d80590aed0bde27982f68e230b9c5c3461988c213cc278878c89df10643bf446585ce0b94594446188c21e9c232878f00b6015c17787570ec213bc2e5861889df11843d382ef0eae13bc3d085cf0e211d8623087a705de1d5c27787a10b9e16fc388c8a903da0b6c0d2879f0eda08743b08703939218261898c1e8af712ac4d044ef88c21e9c232878f0bb2016c02c805700aa1c4430482470af6))))) (q (q (q (ReplayFast.packedGroup 6 0x660658417004e071c103843f08ba023c54d801901ca13b40e583f90002294c00a839501fa2a7c55b8ab3091a14bc35d85150bae01c42c087a88003009c0e3820708ba023c54d801901ca057409080010d750576047815c838f023c54d8025016a08e4581413d87220e2c0a081de81fb00541ca813d153d000661380010ed9028656d808f81422ae415b8aa30572023a050cab90b3e028455680f988222ae2050c0fd15460bb410b8aa5041a0fcc02880f9153a01cc00c80e512d22ae4209840d156a2abc0e380a118e219041638c6d0ac21e6c3c782f505f233ba176c29915710b561918a9e842f03e454e8217038e2ad42098ab8842f0fcc07e8aa300a203e454e8073003202841638ab901ca0094209840d156a085c55742a9882a0f1a14cc01f000602e406580b7080e2ac2149c2e5154503f64b580fd01f60094134c23905822ae210bc79b05e609a20bdc003133e048455a845d08c6143455985250a460b2407140a995621cb406d8a9f14a604e467a401995720aa414c8025047202a42088aad081a2abc19e8413156a0aa404f80e5004e006400f896b0ab60dcc350829302f60bcc16a879b0582040454e417b853200940018269154a0a8c1908aa881530aa414c801f004a000c05b817b04d22a9414d8aa70b3a02a410b417b8532007c1548027003225ac16a817b0b460b062b48a4e82f7009c17982a90532039400180fd0886040421f8a9b078e2a7455785a30ab615c4556817b0a1e2ad2154c2991572167c55182a1154a0a640128269157210345578411155a0cf42098ab505422a941528aa9013e03941798305153a1e6c3278c6d15f10a1e55c8003080e0cd2142c003050a0b2450742858822056c556426b8066085e11d8aa0842710440018211855a04b20f5c2ad1935077e6698aaa827b04f455940cb818e032c0ef41d184220a1413140c995ee0012033c2ed1545000e0018aa300ce2a6c0ee808f85ca2aa2033c0031605003610c82688007000c0068a9f002a07440ae8a52801b000c0f2800d14a608fc09d8a9b03ba0caa006c14f000706e40068aa7047e08ec55b8a53000607ac0338aa9156a189c2e180c9153e030c0f7808f0a2214545588ab3016602942138391072e0f245568aab07fa0d62064c1d115b5003600680c5819203140efca9f002a294a001c2c10d5a06e40ee81d906e22a6c0738aad02422ae40018704801b0b0435681b9001a1a0c34286250c8a170c0338a53002a08f454f8ab7154207bc0ef8aad042609b455282a9075d077e00a8a9f06e22aa40ef8ab50a2a145c559839d1561077e0ef8ada8427005415e896b042e08f405980b104720ebc014828f040e0e4c0378395071e11ec32384490f99003615e8213001a2ab41258257841e09563828ab8801b084c52980670c4a013416086ad037202c41b88aa9053e09542cd855b03d62ad41ff8c71001a0a1a12ac2bd0495084e16086ad0162005411e8a9f15422ae412a8aa50426106c55683711552095c135826286e306e40ee81d903c22a6c073874d15690b06310867f0dee019c5298015047e08f454f8aa715420b041d78aa504ab0a6c136825485832adc11f8aa7047a0aa62ad85a515620e741cc8ab307fa1612033c067154e08ec36a8aa08513309c3138cf483d7077c0f08adc82bb04fc54d402194a62aa414f80c300422a84160826b04da2a9410982628043079445c400384262a941078aa10042000c2b880a914022ab2001c213154a083c550845d005200840ae8aad08ce118c55a8ab308261a4c0f080030f6e2bfc071415d8822081a04ac09f012a0a6402c833d02ba156c1d782390b362a940128aa1053600cc55380630c4205f41b8845d02da2a6c23380030d262ad20b6c1dd025d057604a816d02ba2a9a0b6c33d013e0dcc34b862b012a25ac14d862919ea2a940168213075e15bc2b4813f1536141c51d89ec82bb08ec5748aa082b72ae40198ae30c4205f42068413155e2ad4268878f08be119c5598a9b0ab602cc0198ae30c4e170c154888102ba2a7c047c0c7029e26c2029c5a5156d005655b8ad7156216dc0b6823d1542177c555803b0c7e2ab419b8ab715ae2ac411f80530ca22aa424a82e7153607440ad81270512023c07280fd153a117403981eb156a122434f85d90d420ebc00a820b154916de1ce8ab283770b9c554416d95722a8c06b805503762ac4203816d0b6e2a920b6caa3156e18fc556855f157206ec55885df1556035c02a816d01620ae4554867105da1bec54d866f0d2e26e422e808e8c7f06ec33a416d9546101c0b68ac283772b5c55b416d82da074c0dd8a9a8bbf2adc1cc863e8b0b177c2c2467587262ac2338c15b15a1194615a81d301ae015455b80b71572101c31fcad7156116de07582b3155205b43e042218abe2ab433a8ab8842b2a8c0ddc2ed155102a655b80a9014a029c0dd8a5301b604b45708ab08377082c10e8571155a2adc2ad80b9015200cc03186290c42188c55781bb0b6e2a9c136822107fa16941a08ab107b20f020ddc0e1156206ec1fb8217155906ee06e8a9f01c22ac405c80a9014a00cc2ad807512d60854556867115c6117431385c30376026c55c85690ade18fc54d813908ce2ad468c850c8c7f04bc07d8a0483770134328863f153606ec31d8a9c842b0384558803315c6156c3108339042a) (q (ReplayFast.packedGroup 6 0x6ec00282c900a62a8c0018a9b002a294c0058a9f0272000404f800501722a9c071829b000e2ae45528aad075e02542ad8aaf0de62b52005c001000a0374553829b154a2ae414e8aa3013e000c54d8007155a002c3108b0708ba033c2338ab300322ad2005c005002a294c0018a9b0172019a003c00105362a9455c829d08362a8a000c00315360014000800700161cb2003c001002a004c00280e3153e001c55680a10002001c556802104ae2a82010c00315360054529813900262a9c00280b901ca00040038aad08362ae2009c00100062a6c00280e11562002e5818007155a005452983f9012d001e0018a9b000a00541fb83ff15621cb455c8021156900060018a9b002a294c09f80031536000400380050e5a002c0298aa300c6004c03840018016014c551806300262a9c00280b9002a294c026864b005a00d401980011555018e03a8073154a023c54e405380062b42009c0031536001406e8a9f037a02e400a8a53009a1842000caa1041e001405380a3002a294c00082390ab600ac51f833f155e13dc556400b95522b6c001c00300ee2a8a001c0030002049c002801301ba002c00a806300a605f4002801301c22ac4005845d07ee2bdc1bb4077800a005452980e70025018e0b484771559014e31080768027002c0098aad08ee00545298aa70152197c03180531561018e0058013155a120c55a847715662a9c00a8a53000a037c54f8151038214540814013954e018c551829d0016117403b862102fa0ce457b823300260dd203bc01514a6001405c80010006198c09340638002000c093800b12d6018c556847f090e30fc12a40638262001405c801514a61a740be800b08ba018c55a8015000a029c03b855b0b2101de1ff817d06ed018e005845d000a029c00a800112d611f42428473187e1cb411c83f71609002e0008003025d001600280771561001655c8005155a016c2018003016e0ae40658aa8800f06f454f40058002000c002809d0136001c22e812e800b024c5518af700c60a7400a8a53018a0012003c09b00ae002c1fd8007155d002e031809315460a740628af70015001e0648ab1000631340318093154600545298ab9156e0acc2af8aa50df619bc19c86970c420dd400386f48137024c04d40c980c6024c551829d002a294c06283f70191032e0498292812f03f455a4093812601dc55880590006048203bc05300c72a9c55b801514a6000c0318aa300b203bc11d8aa101962ab455c809700ed032e00a80f914a5018e03180030abe2ae455682ad01d9026e5818a9a80c7018c02c8aa300ae2b42031c063157101de0ad8ab080c700545298003012e0ab455880b7081a2abc2088aad09a21a5c3158c6d00ee104c55a83f30196026c5518063002a09ac529409b802a294c00080030e5633d45548b0d05a9005606d8aa70006015400a80cb1562025c55c401581b62a9c11f8aa301b22adc00a8a9f00aa00040018129025a0fcc09e809b050e0a941508ab115722aa455282130202104c1108aad155e2ad419e851706e61a942f78b0909f2134c2aa8a9c827b2adc00180db154e04a409683f3047e2a8c00a8a9f1572084c2098aad156a157c0e087348253036c55382ad1571036e0298ab10726014c5588aad0252036c55b80550006157c5518ab9056e326a094caad027a2a6c0298ab10282036c02a800100060fcc05b8ab9056e0acc5518aa500de0e6437d8129155619bc22e86971371050600a8a9f02822aa40df829f01b6031402a80031572101c05b82b70e6a2a8a0a0c0db05d62ae209ec2bd002a0cac0298ab11606000c02a80db056a048605b84071571040e06281ee8203103410840f981f203ba07ec40f156e2b84077c003141e039e11d8aa101c22ac41428ab881cb2c2c55240cf8002000c22e846315c902a606280010006189467a8131024e0502050c05b00062ae4124809781c207aa010c0970006008415680ee812f01645814021953e2a9c1748aa30142294c04b802081432a7c52982e915460fcc04b80a90142269455783fb155a15c434340a18006025c0738a9d0cf60282054c0030849028604e83f30a1a26dc22e84cf02fe196204bc2b705720852049c2b71571019e09f8cf48033104c3db400180022a7408080ff004a25ac00c8aa300ce0ad4134408f860a2772005c00b0bca0de2000c08f15362c0c0478a9b00020ad40dd400190fe05ac047800101260284558816b00ce0ad404b808f1536070c0008aad01ca007c0018407158602dc54f80a901b6188452986ad027205ea050c07101422ac411d823f15422ae41428a52814305ac000808f003e000c07081eb0125025e000808f0532024a010c1390041024e0678a6b0ae6171c081406781422aa2000c0010a3200660478ad08003023c54d80e5004e071c103845d00322ac41c8839314a60504000809d012e0484049813c8003009c0e3801915620e4c529838b155600d41c8808f0282081c22e8a9b01ca000455a81cb0a3e0482000c0191562071c0478a9b003e000c0008aa70d6203845548a0f00cd000600c8ab10726294c0478a9b003e031400081bd03922a7c554872d0d262ae200cc1c7011e2a6c00f8019037a072454f8aa9055601c200cc027038e081c00c8ab508de023c07e8a530282032c22e8a9b01ca0a2409040fd9572084c038c053154d) (ReplayFast.packedGroup 6 0x7c00b82e105b604742df857a8527059403d829714660b143a5874906260aac2e784b10e7a13b41498c7c852f01ec0b280ab0146016c02b8055003e005c14b811d09561cf402682050a4e0e9a14bc0ab0146015c02a80070c6612c4102407b9466059402d805900ae01ec2c782dd0a960ab43af87970f5e18cc08f829706460a4c59b42ad946601ec170805900b60b742a5821d0b1e173c15882ad06460882156ca33058a0594319879f0e961d64381875a853f1ebc34887b482ab04fc09d8a7c80f7059400f8017023a028c51982c5011201ec14f8749055605541738a33057a12bc2d44155855605943a98a33058a1d2c02d8055055a125424e8461056601f40aa874e8567015c56342ad85561784390816514660b143a585cf02710aae0b2805900aa160c123822d0eb10a7e177807a82ab0d8c47f407b82ca28cc162875f0eea1d943cb811f02ca007c00b811d088a028c51982c50112015c02a829f029e055415682ed009a2aec228807d005e0acc31185c100f60aaa176c165146602ac051805900ae0c8c10284bb16660b9459242ad8156028c02d805716820ab458d42b38156028c02b829d167e0ab625d8204853f016402b805514ca0b9414f8323009a298c25d81e708c10aae19b835682cb016402a8247045a0acc51982c50eea016402a8247043a016c3d785d105561d9418982ed092a0594156878b085604e444c8649020a272416e854b0f690bb602a8a3300ae0bb2159ca3300ae015415982c705db044c0b389c700b601541d383a50dae26ba163c05900aa1bba159ca33058e118425c8165057a016402a8247045a0bb408282fb0e3e1c9412c861b05f2116c15942fb88c212542f085830f0a17a43c842f9931a1e42158c22d0b060ac2176c05900aa091c0b282ab058e118425c8495015e02ac02d805702c60b740f285cb0a961b7c176851d0f6e105430c42ed845a087436e82ed0e42160c4e987aa85e718144bc42ed8db61b7437387210bc2128c3c289c90f0d0bae3028c7685ab0c641ea42cd885a041a163c4c7058d0aae02b805503ee0aaa163c05700aa08040b342b3931a1e12158c5810f550a5e2c1857d0f69021e0438595052d0ab626584b90f2d059626181648557043c0b14187859e061a10dc21b0f710a9602d805900ae1c44597429f80b2015c02a8a7f05d2299a110c29304410a7602b80550cba29a409d8a7685330c6442d429380b2015c232422180b2015c1108b8c851314e42be854c850f178438f86e70e8e12b43d84285861e0c4441941158986044e08a8a351882172c1428112801b0ac4006426587560d42089c1130e2e0d74132428585a23102141c4e11122126444342819286094c46342798b4a2ee2136c9dd052101d649d84f1128901ce03a807316ad09ae2e885d31219023e5f9845880cf023c0334269928a25344c8893a84af17ac12b426597e6184a12bc5cd04ab110c12a40c9819210f44ea4255888200aa06ec97301ba2b041e88b46846709c457a418d84520b82028c1d906060632027c04f00a22ca2110c2e9166d00fe02a803f10a5085e0c48503034108564558691115d084e1898c7c84230c4c43741cb839609943c7420f86aa1bb44ae420d87da344c1f440c18ba22afa041c0c1010507ce0b8842d09ae32c20cec19d001d020e1e683f5010507be5e78b6f0a2e2f2a0b6cb710b4a2d92006c5bf0b8a172c00640fb81f605b20f5c5c90b7e17142e5821913ba34c42ba40ff81fe064a0f4c3190bf904062be81008193176406440a1845a02820efc3bd1419003e0e2800e83970fec1d941138986044a06bc605133902ee02a80d6813b176404e402f805e02ea0e4c5d9070d071e20083dc808306bc02041c3887614020e0c49503d106fe19f834908b106ee0f9832a82ff0af420b85ac82fb13cc329414b829606120bdc4f3063231f20b4c4f10ca505761d4867d074d014e0ea80528227044c1b4845682b70af451541538c0a1324112415182e220a20a6c5fb186a16aa083c5d3020d052e2ca8428828301bc1c285d9159604f6517840713dd04e618984e4826f03bc1d78306825f176424741298a7a1592090c5031439040e189807d17fe0a0a080c5390bf21c6c2b140fd895e169a078c48f01e21b0207cc4f30d3503be15a823881db258437240eb821e05a2073c73f0d1a1b342da82fc81cb0c4c188887c81c7016c50440e18ba61b0a06fca87079a2a1206ec9731675006e00d80250239036e08b810b0611035e06b80ea81b31be43c740d584a628c2068c0f713ad033e42088a2811703cc0c7404181a2010404540cb93ce01e42e640c98972052a062c4f10ff902e620c85a6815312e448a40a18ab222a204fc53f06d502762a186ca8137229420c8882811f127c04784a7095223ba04bc059056e27da04ac92d12a5000e0018adf15a609b456c40938bea0cb2047c49f124a127c25288f680ef01dc57e814914d901de09b813f14bd01c648c84f31265019e03388170ff6125c403406780ce1d043f9406789461e8a031c063163e04fc53d4063829e04ec538405398521432026c15312e100b618982808043094c1668319061e0bea00cc93502c500560f0850c802717d41f483ef01aa0222005c8ed0bf1001e3c0814302aa0532002c2b90f29000e0018ba504ea2dfa001c27904e22dea000c0031536))) (q (ReplayFast.packedGroup 6 0x1bc4091816f083e28bc14984b513a20124293847280b7016c0ff40c984020bcc04fc07f03ba059a010c0210a7e027c52c88a900ef0d7c0db40218b06008442f884d0192128c03b885480430084064c385024602a40b780a38de2048c19e85d9070a08d408880c90526049469e89a28043160c1fc80211216250c4948077822201bc2e784e5080201dc1ff402187f2160c0108903050e23c2010c5cf0b0e18f4272822f0b06068c48f88a101460b3c01088c68347173c275873f0b0e18f431c84e5022208bc0378583034e105c1ff889308060b3c0ff8c250cb604140b585f90a2e068a1ffc6bd0146112c0db835307fd069e2e785870c7a13941178583033e07942008893034e100e01088ba834f224c2e784e90c1a13ac38585870c72139416781ff184a196c525810502d616c42c581a704e216aa200c6bd022201bc051845b036e04141bf82e102c6152c07d88b887ff0dfc1d1411184560442117c2c5045225ea05fc581017d027e117809e828b1814100814487fb21340cd88548247176409143fb839a18d442a4123870a02a411a835b06ce00ac09180c887f3160c17c43f793b60c6a1f9c39314410fb61d383a906fe0db21f2c59104910bfe29e82fe85f327ec17c407180e213c44e543dd812a15fc19a43db897225b21e8c9eb0eaa0e921e7c313114d0f361e6882f062221e21e6c313061e20ea19ac475066904ce02881d902660b721e4c11914520b741d9c36906ba06da0ebc3790456088c0eb43778aee27ac1bb40eb80de03aa1c5c0d101e10e1e2e582d30d810de616d82e1022e06da1bbc3b50b7a287a0ebc1b700aa0b72097c5d9070a08d450881d7025e13742454375859e3094397830686e702c41318371863e1cc214ec245184a0a721b5cc1f0ee50d96177881886c70c141b2435985c60b721abcce506410ac6058831f12b5062612a8189076d04262f682cf184a07fc111822b02120a4c158434981ea0472113c2270bf502de1978531016e14d219ec0a7016a109a19cc9e910950ace159886511e10cde19b88f309421fda19bc4a70932200a19ac81109461fd218dca0b12610c260f88183131d048621d8120860b10d4181c1db01e60eda17ec0a515010bee2f584350b990be640a890285c7046c1714085810a02ba17bc5c70ad6124a176c0f303250b8e086802a820f10ac08342c78a6a14c427f80ac82a310bc27a81508567128424c87f4850f13cc2e78a2281b707fc16782db044608ac3bc85ed01a20ac414380db021a042415542b181a2281a156c43d050d080e1018c1685570b3c16d822b0cb607fc079811c81cf0c4418c8a5d09e205c407342a583a6226c1024113897e044a14fc31315910a7611b832082a718144b140d783fa054c06b429782e211a20dac2c9058602ba00fc0dd027e007c1e783cb07a2295a02bc057036904b60ee8492811f09140968246802f005c0474257802e095a12ac01704a9032600b80c882a7005c0a940d1802e0342149c01706110a1e00b854481b7005c06d40cb802e032a025c0170095001600b800484b7005c30b421b802e1c5a0e1c0170385070600b86b2836f005c4f34191802e108a0c3c0170cad05de00b898682cb005c3c4414b802e1a0206fc0170d2502de00b86b0815f005c05b40ad802e1092015c017005502ae00b8bf2814710ac24c8a4a80f706441f2407783ca27f202dc10900b3005c4564057926e06da02ac017022e27e200fc0df14a9005e00b801f0c06290416d401f803e087400b860304b626043c986550f22008e2be831a803f007c23082f7002d007e00b84c51856005e02d805700aa008c00b816500ee0164163836d0526007c24a804d074e1d4421081c0803f02b43ab80a3043a0b1c00f814b052e01ec0c3821b05620a1a03dc05700f60a4c02a801f044a118405780ab0a16018c27882ef0f39052e00f8059002e01dc01182c706da28cc4e386ab07c6052c0bb84ed062e02b43ab80a3043a0a7c158861e829728cc02c801700ee008c163836d003e0c94055814b03f102b605780ad0b3d0a5e0b282c70eb20bbc3d742939466028c03b82c700b2005c011836d003e0ca40fe814b064601ec10e80af015a167c3ab82ef04371dec18c829e80b328cc149821b00b2007c0fe83290142016c02a83a3074a289c20b849502960bbc00f81fd08c2079403b8a33058a1dd41358296852728cc0b282bd00b601543af82ab07460e9420b8495051b16b43ae85e084370ba40508077003e28cc162805b00ae015417782e505c61dd43d7878b04d60e8c1468a6914ce0d54192877f0842052c10d877a851b015402d8a3307460a4c05082ef0f5e007c4e380570292053c14e8323065207f459b82a5165a2bec2fb8a270afa00d414683db157a1e34598429d882e28cc162877500ee0284135878b0f5e007c02b829d162e0d54192877f0842052c2308297951a1dea149c05b00aa12541d2422194e6053c590405980b2015c110814f027e2c52110c05900ae0154532813b14e9028e02c8055048d01de00f8a2906c628cc16280170146023400f80af00ae015408c81b714260c8c23087b300f601dc17784ee80f705943af82ab0441007e0b2801f052e1d7a00fc07b14660b140b280af00b6015414b874b0e920aac189829308c2007c1168759135a1ba43a884950d46298200fc07b02ca) (q (ReplayFast.packedGroup 6 0xbda075c5cf04d50036180800c81b310dc1b040d78b8e28da067c03501b102f621d80ce806f0cdc3d6401b803604440128059006e125400d80bd03ee03aa05ec037092a03c400d8115045e01bc06482830626018619c84a3093a212201bc01b0222009401b80598a86050201bc01b00de00dc00cc10f003100de00d811101e200941bf822f022e01bc08a80210bc21c9430d803706c603e44fa874706a608741d1817f12f500de01085e10e3e096401482cf184a07fc5088373043a04140458037034a1d1c1d781eb03360c4c445403786320ff40cd83131125006e00d84950226006c24a812501e2177401b816301ae0f2403340378036125409282cf184a196c01b8291025d00de61281ff01e6061c15884950232022c1ae8736803707b40eb813d03da0da400d806103ae0164092802904ce03c401085dd025613341dd83cf175a00dc05e82730e8d02f62e782ef0bc21f3c38f825d0e3900de5d68b4d006e08b411a4037832e0b845c082730416087c332831505ea2d7c2b681ad16e62bb409d81bd006e02f21e7c6a7061e0bbc3ee43bb94320c3c17787e486d30f240f6429d80921aa2108c29d0622084214ec835061e2092095c5d5158a04aa0f6c0f1024a01640b140f981f20c4c187883c82c7058c189830f0775058e0b1831105de1f2a0b1c2ef0f7503e643d83111061016609282cf11520164030818480b303c416781ff024a309432d80f300b2036c10e88a900420aac08485e10e3e1c7437386c506ba097c0b1802112aa153c2d88a190626218c42b80f90f8d049611481ed058a056c1bc837f024a29ac0498ce50539056e3bc82c503da08a40ad8368825f1774097425d8a7609721ddc2ef0f790ebe12c88f50d7e231446c81a51235097621584e3077507ae01088450fe2213a0afc1ed031a1de411482c504ba2774006824302be0caa078c0f1045230940f5438b86a216f42bc41eb81e208a4092818d05b60b140ad85f503d625fc020833286d3092c0f586eb12fd03c608b80f086cf02ac12f42e386b60d9c065412f830a125409780668523035c155414585c6061c170413d86fe150c01385d9027a27bc21e8a2f19ca104c50d40f180420514078413d8bb204f43784287880e28ba0a2c111004a0dfc03785cf09d61ccc385849502360e9a078c0f1028909e6385873f0e7216a20d1c5370b921bfc2a7414580421ccc24a8113110a0acc48b87f8804b06dc012411b882e169a078c109004203c462184950e6503c608480210e66125408d82db05ba088c171835d01e1046e1d982d101e2115a084c5cb087210dc02c40ab86d20d7417180ab0f4103c6086811b0e6e0b8c055829306fe0d44051ca51073d008608b802080ef09e45f1401b80ee006a010c0a3004205140108061014500862c08583004203c414380bf02122252078c0a3004203c41148605058a1c8c19981f5053903c61af81a301b60a4415540a381e2028c0378021050e22541c5818503ee0b141f28249056a0caa1c5c021050e22542c08583017e04263bc83ce814703c4051858300420d8c3bc8109059e30940ff805b0446196c1b9808b034a0e2c1d78313108610641fd43af8b06224c2c984190c690e2e42f831311410d8e117835f86be20e4189887686bf0c3c188882c86332224189884c81e303c409142878b02160c1878311114e02fc11482c503ae091401483af01de024c4f940f181e20c242c1828686131de40c24287850e04940c682c503da17d40f58333035e25fa143c021046b0bbc113c7d5061e1f8a0d3c23702ef33946508a1a81e303c401081a70556160c0bb8839061e20b20d3c229031a0b143548069049505de2c1802106220bbc3f140f181e2056c010858302c70bbc3e183130fa9056e2ca812481e3160c35780f105de1fa2078c58301e2106417786351001044e1c285d9046a058a010c021022a008408b85810b06044c17780f11031044e08981170b060bbc40882871001048e2c0858306c9044e01081130042045c2c185cf05de0f2430281a30f86069c3f18957101500660fb80188043048c0ad8177014600820d2c54306fe0d6c220873a82ef048c0ad8583022e173c27482ef17ee2044143880101b61f8c18c85fa82c70e1c16d82dd04560e2a030c60502ee07f40eb822505d61084299837f06b601844f841238246173c2748bf7044d048e0ad81170246160c2e784e905de2fdc3e186050bf6218418b87e30e460aaa0adc1170b02160c2ee85cf1212058c3c1894109d2139c5fb861b05de206408881a50436105c0cf81e50bf6056c2d541a58b02160c4a08287124d05162c0858305de20640a2817682c7045c2c085830f4e1cfc17788190b1a0bca07dc0a50611028e40481a503ae0dfc2a5823b05a6043c03781f701460cac07d8162843712e403788c114060f6c07180258436009402c4291898e0804179806f013d0a2e0f081f882ef07f4175822503ae0b141648027003a165c04685090ed206ca08bc22d05b602862e482d105a605dc52c40778b1e22a4050811700ed09fe14586308037163c45480a100360b4c0bb40f1886612ac07841a789761cdc13f843509fa0d8c1ae83c0834712ec30284290ef230942cb8223045602ac62140f18bb20e14078838705b9049611482c50ef207b40f582908247131c03780c900de131c46185d9070a) (ReplayFast.packedGroup 6 0xed2051cc2500760914157814107920b6c2df89670006019c266812b020e0b8410c80a3184a091415782e105b617142df85c905a200fc4b385cb046e0dfc5358ce5043e006c69c832b06a209441ad8a4706b2164a10cc505032e2eb45a68b81176e2fa414d86610da22bb409d81af16e506e65dc826f175d000e16d85bf12ce02840a083c901d600ec17085c50b920b44083803f00d20b4c2e58c2506fa049424a839d07360d4412283ab055e06e411c80ef01620adc19583c5024e0794128849309da000c01083788007000c0bd809b17cd06e62df85cb046e05dc535414185b616fc01d82e10b920b4408380690b9630941b986a90766114c1ca8245145e0da2005c8ed00161cfc3a28ac90c6e14744a240ff811e0eb444f893b05ae24f2047c913129e058c4a6403b80760f2416d810705c217142df85c905a200fc17b823f12ce1664047812b099a019c5cd82e9169d028e03384cd0b3214142118067099a16645f6408f80760f2416d810705c217142df85c905a200fc17b82c3047e0af4034896701420b4c2e58105184a0df40928495073a0e6c1a883ab02fe023c0f881210432028c0a0802104d215f44a3893d1322253a051c5f507c224740d940838fb20c3c3f2404f884e0e7a01dc10700d20fa409582db05c21aa41d982c50c8617142df85c905a200fc17b8c250586098411f89670142172c1ff81f70e6e03fc2cc842501460d441bd8393011e06e401d802111c603941298171083e050c1d6880e8077013c5f08ba117ce2f445c28bb315ea0a8401d82750105028e3b380a2884b14145f684238042106e4768bea87ff0b6c2df8967020e01a41f4812b05c21aa41d982c50b8a1724168803f05ee309411f80a10b960e541a883ab0b32106c01080e5083e077c2cb86ab07fe265c4958945142e252a20fc253132e09a220dc2db020e0b842e285bf0b920b4401f82f7184a02844b382bd047e0b1403483e90d520ecc24a85cb072a0d442cc83ab0836077c2cb86ab17420b945e2441b881a039420185a885ef0dfc17b4107820e092a208c6a70c3a10ac406888e86f307a44c982d5928e2344457830f12c907a646982d5129105ee2f089df0e3a2fdc38f86fd049e248c0f488ca820f0b6c16982c3020e0f241bc817b075d05fe1dc83bf043105063b182690b521c2c12c81411226231449f417b858616fc4b385cb06fe29ac0bb84cd074a0e9c1ad84070f65041e16183af05b616fc4b3817b058630a40b282e102ae079461282c50142106c0bf80eb0822133403383a9082e006c072819f124a073440b8107120d10462df85cb113905ee16183af184a0b6c16280a1082204ac20d84cd01d6013400d80e5100e1f9c0bd881688370b0c1d782db05a20b4c0a283b306fe0e8c69e8a6a88230b0c1d782db05a617242df85cb070a05dc4f740e78f761f2c3e980e70fa1103639980f90e520f32200c40101ca100c2d689a111da018a201c70b0e1a2b24326892b127610c440e44018bc21ccc39289bf06bd0ffe497897710450fee07585570e1e0fe61af80f905ae0f321f4c2db05c2049425586a887872d241748b94803b00742e485bf0b9613ec24989a50a160ef451c401f8fea007c46a424f918e250c31688a082e713c4031407980f205cc127428587860b7a072c28501ca20fa1e9c86912762564467436386c61cca1e7c1e10641034e1f483eb0bea16540698cae878b0cac049876b07e10f0e0fc896e853b173c14e85e0870f0e1c24943bb88160f0c28180ae875f0b6c12382d104710e1e0ac848886e730a40eb832a86d303bc18a8238855b075c614896e85430a845d942198db2009c1e2419d976e2d7c5d68bbf161e0674576402b939a0ab4015410f821e219a045c3610bda08641e9837101150d8e07c874706bd0d861678a1106e6022a1acc89f0fb6225c4a888b08573097415c857686af092410583e501de181418a4319877e02ba129c94d10da234c18c893e82e3037442388b31106237c129817116250ce640384f5101d0cde3348cae852f1f6c44f887d114a225c14b8832851f04fc0a7400d81260ccc020800d051d0c662e88958862b0a441954301836e0d6217bc23f0a95053e4de8a82827f05540a7813f1636157c58a42f599ea1ad40618ace85bf180c199404980920d2211ac52b0cd908865b68b5b15ce017c54441ab83560ba41728b32835712cc5c4415582aa088203fc2290446044409882cf0562196c0ff807f0d3206ac5a682350c4e178c178801b05d204dc5cc40238046207a04fc09f065d0a7638f82590e42113c10884e48523029c058820484e70b3c12b426b969a0ba45cc425d8a8615dc69c8350846b2a4435a8aec845f17cc178421f85720d5a107c98b12a9000617885f30001082e12480ef065900c619982a50659000638386b500620002069c59701a60faa101c605040507de0848c4280ef01dc5f6411f823e23da0f3c807124a079c42c41ed823e205a0f5c0eb10a2243445b89010a760b7c38c41d7816a3212035c1e100d60052023c2db05ba011c60841bd870a17641c3848f05b60b7421f8a788047008c40d419b822a244c2158541089905fe14e82e082c715f429c820e82831b9c37e8995149a248a09ec3bd076d04be40984190fd503363b185e70bf203342d341258b7e0e1c1be81b680b70b3c02d40f18b76)))) (q (q (ReplayFast.packedGroup 6 0xbc42f18627047e33d403280c7006a2f2209fc967183a16ec2dc85bd0c06177411d822b027e0d6c2fb81b3029f0f841a8413f80c609fc12240c3800600441e4801f099a259c2dc86030256052c11d82c9058609041168229018604d605785f7019f0dec01d85968187259c60e81f102aa1b445a882e91739007e00180110296042c16482c304820df403a801f074a0e9c1ad84270166101447c407582420c640e1401f800608ac114822d04460b0c008810b0476052c0e480d106fa0f24164824105b2041400f80750166065401d827f018616642cb80e90bed031649e894709e20b5203ac495187a07241be82bd015e12440f8802101d203141a283a3082e16ac385870904b22fdc065857d00ea17e2065c93d118a2442062c5cd08da11c4062814f0afa04fc40e40c5927a20840b98946803f000c008814b04560df408582c304820b6411682290662007c0598195007609fc06185970bed030e19481b280770d6c0c883a2803f12540018c3d0476072416482c3048208b4114821d015e12440f8801f02aa00ec3ed881d04ee208a01dc5e10e3e1b9c01d82270e6500ee3a384ad103d007e198837d08ba11e41a1899b16ee2f4454c8be117b2030c0674011800608ec16482c304820414111822d045208ac334803b030e0c0433980f701e60044065815b1376074418b8323038204d42048383081e0ec41038c19071a0fac11080c100c603140cf880104fa007a110c1550da208845ef8b51152a2d845788b7517ca0f2c3334207899a019c02681d58da21d820adc0cb002200ec0ad8981055a081a0adc0030196004401d818701e603dc339822304560c0411d82c905860904266806700ba09ac2b3815b03aa1d9c36983b083ab0e0c057882b03c206aa0adc067099a039e282842281970044001803b030e03cc07b8229045a19cc111822b060208ec16482c30482087461e8385070203ac05781d102b611bc24081d503c2140c02680cb01ce14dc12681ab07ba05a440e424d81d609ac3df831309ce183c2a783351039056e001803b030e03cc16182c900220e0405781d1070a30f407b8229045a19cc111822b060208ec15e815b049a0aa4512424d81d60934136c02104a305a41e9424d87f609aa0adc0030076061c07982c3059200441c080af03a20e14111822b060208b461e82d9045206840ad410384320624455810310d108662be858310d6040c45742138452068c307807883a30c7c4dd415b81d6090410e815b02d20f4c0c4c58106c905a62be858310d624f44ac88d082b71254075833108d614dc03c860f0a9e0d7c39983d280f31c9427385e101c90046001803b030e03cc114822d0ce6088c11583010586090415e8105043a004460c83a5074e0d4c1b683d903220f8c03c81890d561adc4dd804d03c6039c28281bd02b60fec1ee82530fce257c3fd4011800600ec111822b060208a40b484cd0c060044029832f055601aa008c003044608ac01d830104520aac008419f8ba215f43eb82130f890316408857d1025030606080710afa276a060c0710afa0c6a008c003044608ac01d830102d213344c085dd092a061c07980f7045208b43398241020a08743be82ad092200441d1835305520ec4060821903ca0c8c0cf835f049e038406288fa833f17442be83cd01c213ac3ff87de81830af40e88155064603044c189db17dd03064c1824e802312443be8241043a105c15483b1018208640f28323049a09442be819f079a0044409425186be093c33589c5151e26aa0cfc5d10afa0f34275819f0d8e24842188932849b09344ed824e849b15f403842198cd208ec12082190da2091617885e30c4e0bd411fc9a715050866031828f00e1030615e81d102aa079419185ad0e161c4c37386370a42073412780c1119107463688bee82d31254001803b030e03cc07b8229045a19cc111822b060208ec1618105096e021c0e8847102d20d4c0d082ab043a056a0b4c003058608ec114822d0076061c33980f7010e088c115830101d603cc3348241057a0b6410e83a3082e20ac11f830d1376093418b8323063e064410c8215048a238c01681cd02d22172122c155044220743f683550ff5086610c828c847f105c07582bd047e0394275870b0b5508fe20b80210519074600182c3047608b401d81870ce603dc043822304560c040e842198b02160c48489410d9e24e20e8c24100f2151c1a4415b81d6050409180e501c222341e940bf817e0c4444a4141853a03940708c211219021e2ec85771942124a01dc00304820b641158027023a04241ae803b18320e941be803e8077000c16181d1000608ac013811d09561304161810906ba0b64120803f074604ac24a822d045200ec2f6873106e21aac0c88596807f0dfc1a585db00f2173201dc027023a0d7411d82c304820e8c20b825d0bb600ec69e8305043a00fc0f28087020f0084072800a807f090415e803f00260cbc051c3170299021e282836311da2fba01fc2bd007e008407284030b5500fe28282bd080100ee1a781750b99000e01d82e105b630940018245007e021c006826c807f091416d82d102b60da2006c5f50019000e01d82e105b617142df85c905a2041c01f806d0b9630940a08003048a028c10c823901de02c405a832b0a1a15b420a42198b9608dc1bf8a6b034a03ec05780970826) (q (ReplayFast.packedGroup 6 0x20604e80cb159a1b6c37382590101032e46f88bd11ad027648388e1128a058c4a34081819602044e4881c8103032c4e4893b128a2374486403983ca03ac22e83431336124c1f784ed0a16324c60582d5016a08e43d2803901fe238a01cc3c317a22bd45ec80390101007e24a80030452088c0058055023200540088105045a087401085e10e3e1b9c04e85bb003e0c5c03240d389f602ee1cd824880cb0084032401f892a00842f087270c6e1c7c12c86e704ce16641be8105043a024c19581e5035e007c27d835306b6154c227824f159a235200fc0210bc21c9430d8341003e046c1f8401f8042007a04ec0030452088c13380150b3208ac068800b00aa0df400882d9045a027433b81d7119a124a04ec021065a0cac2f881e502ae173424981a309da00c64ef824e803f1784399871f0e4e1b9c31b801f05de04bc2568226803f148417787e110221b8c3e940158006002c1148185000608ac111800b0216052c1bf8015002208a400f84410166069401581a9065601ac10f8321056a0dda015ca2d0829007e00583c91302000c115822305b2042c0a5837f002a019c266812b0526141400d88ed1492007c2de8beb0582087c0d5401f86fe0d0c5378578802b034412d85d9034e0272005c01100060b64111822d0456007c015811d01e6002c00a85db0062151c12b408b8026064419b83ea8063007c282802b0016000c16c801104560474079801500ce13341118369025600c447687608063019c266800304460da4095822d024609aa00ac0030446180c16f832d0062082c61480bb0619002e001822b00560474079801f00220b64114800b0cb60dcc4158053002a0caa005c02b003e260403384cd000604ac0088223045a08a4282801b11da2ed45f48b4b06c2019c47680eb01ca1694005866b0276205a021c39f0ace01da015c00304460424086814506ba114c078810d0006088c0a2835d0212007c095801105b208b4114822b092a13042ed810100860bec1a78599060a0edc1da802b031613b402982fd0d160c5c04480d30bfa1cfc3a187450dce186c31b808b11c605b406e851b03da079a045c003045a169c0d189a1128a1dbc43440438bb60b6404588ed0a0a176c01882970be217341a780130b3229140218bbb176209c45794101803e03c426085db092a04340018223028a042400882d9045a08a410e810105f60d3c0108305076a00ac27689d88203022c07dc02106c503c60868003044605141ae8109003e0044116822904562604149837f06a20eac0788495003603ec0158317057208f41d184170202225c0be88a4820304d40be8101128904d64978859062616ba080c1cd12920c4c4cb40fb86ba0d4407d8101065604cc03589b2820315b402989b281f703941d5841e81e30dfc1ae810903ee0e941cf823d067a0972015c32b0e620a44131401f800608a4015801f0555037e4108911094a251a052c0eb014a21ac4108911127a0c4c16640658bc21c7c38e86e704b22fdc032402d805a02962fd8691014900b6474802d10d5029651e886880cb273c032861d118a16c42a7893880cb241452e88fc803f000c111801e8057000c115822300220b64082822d0452087401885f50c06007c08e804701d600ac0de836900ca085c41584ed06ae01b4321820506560c5c05280df0042030a06fc0eb04d603c41a983f1082e03ec072868e814b000c114822306560d5c03680df062e13b41b480310c0608b4075837302de109c1cf836f014a01dc1ee80c2814b000c11680eb045209ac05280c281f70cd4413809481e303ac0a080bf01ca288a05fc41d00b9029619a81010129019608e80270062180c2fa837306ae01b432180a50a160814245832b07260e3c343833b07e20192052c64301621ddc2d08065014a0e644f040a5878e0832032c0eb084e09b403b855707f608cc5d9405d866a272404a402b802200c43018003045a088c00f80eb05b2011c115811d0be217d41b980d104521254032802b105613b4238834900ba0d5c036820506560c5c05280bf0187039463e40bf817e1ba40c440a5845a03ac1148213010f0d7c63e405d802200c430180030446007c115811d045208b416c8047005620ac27685f108e20d2429b846f01e603441db83730bea019424a802701d6087452283c100360394272855d0c9218dc02e8249058208dc190819106560e8c0f283530a3a1544127405d8bea190c1ce839b07e100ae0688373006217d4301811d00ca03ac2f8850b005601b411e8395040a124c19585d90d0e09b402e402b86ae0924078802a80cb02c40528c47042e01942cd85d9070a124c10481e10655019624a80eb020a09241ce839507360fc404385a100ba238c01080ff02d209a202ecba105d22d4a00fc10d028a0d744e04011800608a40088185003d00d60c081d0803f000c008814b079208ec16482c3048208b4114801f025600d460c806700ba01940268063016607e40d540b38882060c09e80fa80cb07c435b80cf015d018e28281d4806b007c001801102960f2416482c3099a259c2de803500c60a14057856d077e0eda031c1f1143a07844b74035800600441e4801f099a259c2dc8229045a0b0c301812b02960b2412080c3026a000c1e484cd12ce307411689810bba08ec12080b303e212444b781d90182018c09f833f0722) (ReplayFast.packedGroup 6 0x7c20a801708aa019c03180070c8606641358021014a20ca00bc4cd0176005a00fc003045600240ff82dd036e088c00781d70022014415280ef000201ac09585bf12ce172c120801f099a081c1d383a50eaa0ec200fc0d9076600563d983a28023075c2e485bf06fe28ba007c009000204ac16e85bf12ce0b4c0018229045606dc2e581ff044600441e484cd00ce0054007834706f6099c2cc801d065607c40fd80af0a1a0aec1da823d000e1b445de82e71695007616182c90476090405780070166018a007c4cd003a0cac0f881fb04ce166400780b5057608f40ae83a506b60cf2007c59900ce1334057800f011a015c1df83b50d1601da00ec23b003d00562e485bf06fe29ac2a58a2f080e08f41d340118012000409582dd0b7e259c1698003045208ac0db85cb03fe08b4111801104c2005400e82390062090400f800701c60dec1d484570f66019c0ef806280630cac0f281cf00a6115420a806700c6001c32181070339007e12083a506ba019c0d5401d8b9216fc1bf854b145e08ec1b940158012000416e85bf12ce172c26683b308b1000600482dd05a6000c114822b036e16fc2e581ff045a088c092837d002a00040eb801f006207e409380bb003900c62df85cb03c204b2000c003044608a4116822b00120b740ff81b705a6049400a85bf12ce12ac075849506fa172416585cb043a00e41338599007a029c05880b50586049c19582bb003a124c0f28231047a0d4c171839710e20114276816b0002008416a83d703d222ac17f88ce800316640188a991622052400040318b32178438f86e70aa600c201ec0390472017c164824100ea00f402b405f86fa0cac05d81f103f613ec0bf80ae807b0df413f835b09f6071c1d1403986fa15e40d389ee802b16fc4b384ab01d617242e5801500720c5c01080e50d1100e64b384ab01d60df410e801102ee00844f7825103be238c08182bd06560d5c0e7806d0412105200ac5bf12ce12ac075849506fa17242e5821d002a0c5c028801f06c6039403c84e90c362fdc2d482bd017613ec1d5841f082a13b42ff401f8a0e0ad41e78492802b259c25580eb092a0df410e801102ee27bc11c836301ca01e4274861b17ee16a415e832b0176073c27d83ab083e270c20a401185860c52007c35b03220e7c3b3837b010a0faa005c241064614140aa86d115e22a545ba805f16c1002600182290016061400f80030452088c0058055002a004416c822b001217ac0598255005615b419582df00d6176c4cc83b48013007c095800b0232000c1118055002a004416c822d0072306403385db00120d6c00780ef03ae1a1c2828beb018209aa007c32d00ca17c44cc40098006088c116800b002200541148119003e04ac01c8c1900ce042c00780ef03ae290c03186870012165c193804d007a06ca007c11900ce065c082832b035206bc2cc82671782019c282800f11da030420881b90e65003e5d58bb516ba003c575406581260cac0d783ee8073007c00581190006088c02a801500220414116821d092a1334301896705be082c19685bd0b7607941cd8395062e0d441d5803900ca0fdc1ea4065920624c41fb84d4807300e41ea869100e100e63488933120a01c426a401f800608a400581850006088c005805506fa0464085801500220414116821d003e0484093803900ca306406b848b09da166404080df0bf21cfc37389c9128a2074252890c8103133c1be845d17aa17e439f87450dfa18dc04084fb17ba0d6c0e5851b013902061d583bd013a017428d892311c9019609085eb045608a411180d10232015416c8105045a087424a84b701d6020c45183b5035a15b4238832b06660d0c18b85f5042a0fbc02e8065010209da041c59901d612542f5810513360ef41a08471013a06842b6832b062e0c8410a833d03de017403282d713690196041868880bb023c47540398016042c00f8121024e000c1158229044601541be8119002a0044116821d0072122c2768267017e0084276812100ca228c2b6805c80cb13b42f583ab077a137c2cb806506420c9c05386b880cb1664010832b03ca05ea01cc22b0446034402a82d9092a008401c88a3076a15b4276805d93b20caa01cc495004217ac4cd8471034215b419583170bcd007e00182290446002c02a837d02320054008822d003e306406b80eb0072017419589e309da308c032840b0aae037c27d85f906a61cfc37384eb0512020e18788ce80cb01742cc806480bb19dc0eb805c80cb0cac5e0815705ce2d3a02ec8cd091500e600f8c1900160464001822d01d608a4111805506fa035c00a8011043a00e42ab8095066a0174372864905de183403283ab09f60d4c38082d7010501964c4808309c900e6010837d020a178438f86e704b21bf401c84fb06a6154c22788b51112242406a890a8073041403283170656278c2058c22803f000c115822904460344005805506fa046400a801105b208b410e84b7003e00e418b80ef0cee075c10a86870012031446684930b76034a062c4b703ae1a1c1d5899b04d211c406580818afa24444a7895f11a100e625b849501a20df40cb8105043a0cb4049832b0be207940f881af02ae00e42dd8471018a13ec1ad808101fe220c46b88eb12be22ca062c599065607940758495075609a4065857d0189032e5f7820f0a25))) (q (q (ReplayFast.packedGroup 6 0x4400380ef04860c941918005013d001e16d82e1000204440128029000e0b140af800d052a01041954007800201bc088802500060b6c00885c90b7e0b2c2e582e1020a306408a811701d6043c098800704da141401482670b32009c0c980eb0012006407288ed00e62e0c20f868f17622f0c5b18a9707ea0a8c0e28033018e026200cc06105f20a0c1fc829f122e1cfc2fc817900e21ffc2168974801314142cc80eb00f2002430a841b06a610341b1873307560d7c1e683510a9227fa008c5c90b7e0dfc00f8287074d001e037837d070e123c3cc83da800700040888025005212e400182550032001c03581330829001e00084cb022e001c11481150972006408880250006077c0758495043a03ec07284e70c360afc0148255004e004400a82bd0b5216ac471809b04321064140827a802b0cac0dd81cf0055004600084b900320444012802904aa0dfc2a1801105ba16fc00f854b145e1b846728097082601ea008c16106560b0c11d830306820972003c00102220094014800304aa01bc17082db1012008c0ef816100de0cac181834706820efc00a40038002132c08a811701d612e424a8011043a08a400c800301f60c5c003401980de0062001c001022e0044114821d09721414265811501d61254001859901f623b41288bee8007000408a8117002208a425c8505099603ac24a8111004a01bc1bf85430036039447682530aba18bc00182dd0b7e152c00f8a2f046e101c672803b083e0e8c46d8353089607aa001c2290002132c00d80e5022200942a1837f004e064c08b811501d612e424a810502c2000c00e832b016a0d4c11d838b069a0972008c001097214140888025005201bc16d80110047075c696801f01de091a00fc37f14d50046000880905c20bb40b0810505b6045408b84cb01d612e424a8111004a01bc001832b016a0dec16283af003629ac07284070cf20072007c22f005d002e1ad808a80130a7400f400781ca23b463e40058b7e172c1be84b9070e123c14588be800705840ac832b03c606d2000c00104061814001858f031a0b8416e81ff045617142df81b7000e259c044800910e60d6c0ef842107d60eac1a383b9073e001424a8317001e094c3f7800a801f008420640098b9216fc1bf85730a96087c65a400584061814196832f058607d40574003801208b411482230002080c002822505d6015433b82c30476090400180350382033c26c400382ea000a002c0010012088c0078229055600040048223001e08b4018860101d61814120832d06660c5c11e8229043a080c0eb800500220e6c1cc838f0aee0f7c27680c3065a0c5c0108043006d00460008605001200c4120832d0666074c1908ca90406075c002822904460cec007822d0c0203ac18b822b023a03cc013833705b2011c10e80110a8e03d42ed84b107120f1c02283eb00460854129817100ee050c3e487ed00fa2792011c32d062e00840218023007a216c1af40458842165c11a4043804201dc2538211007b13ac13c401180021814004803104820cb419981d3064232a410181d7000a08a4111833b001e08b430080eb062e08f4115811d01ee03cc013833705b2011c1f9857706160e5400d80e500220edc25e82a88073244c42d890c802303940798c2d04a600441f58171023e010c24d88db0b5d00c600480010446003c11482ab001208ac0008223001e047407982290c0a0b64018832d06660cec0e989a9056a092201bc02310b6021a018c001058600c401b82c30c0a0a2c1978527100a059201bc605006e07d4056852c806f181405b4031801208ac0008223001e08b401884b10c02176c08e85470b3203a407a4031801208ac0008223001e04740188317064607e40f08001057a181400b8532806312c424a8223001e08b430080eb058608a408282030c0a0cbc0fa85250a5202bc415838307460d4c00d801f81ca007607088f710a224040a888b6801f02ac084825e8013000416d8c250b9617142df85c905a20d9c003834900d2092c16282db0b9200042e582d1184a0d9c2df85c5000e0d2403480490142259c30282bd05860024095800f003e0c5c19181f9009a0b1c0f0852f082e004400d8021051a111c01b801d0ff1007e1618605065e07d405683a8803b0b5c159400f8002309416d85c90b960b441b385bf0b8a001c1a48069057a01240078317064607e40f080010c0a00741c88532803b0e8c00bc4170299004607287c90672203c3fd81f30fcd003e0008c2505b617242e582d106ce16fc2e28007069201a4161804904061814197852903ea02bc1d18383075d002e4918a150b1100262588113075d001e10182eb058a000e302822505d607f428481f903b207840d9898f07ce14ca000c00905ba16fc4b382d3000608a411581b70b9217142e581ff04460004095800f03ae01ac00880ef0d0e001c1e484cd00ce0074124806d00160e4c03b400b80160ed41a083bd009d002e52181b1148628e402b832706b6053a003c00f001207fc0eb800305ba08ac0db822300221a1c077800100d604ac2df89670b9608b41528051000e0d1c1d8800b037e005c03380e704d5002e12086690016051c10380210da20364410881d1342209a003c00905ba003c02881ff054a000c114822b036e088c00880ef000201ac18b812b0b7e259c2e5822d043a) (ReplayFast.packedGroup 5 0x7fc1588027059e196c0c78005012200a412a8a5b09b60454037800f184a0874013802903fe0b3c2f6803f0bb6012c0048007092a00541d04007820a04c4003805d02c2004418b821510b60c4c434400f8002000c52d877902220c2402d8c2503fe0ac401382cf0cb6063c002811500de2604007849507da005620b833d06ea0c5c07e401391620c4c436400f801a002c000800314b61de402d8c2503fe0b3c08a8105043a00a4037807f02c2004418b8039001e251413e892a801f03b40074011860e0a9c195400f92aa25240cd892e801b002c000800314b61de4088830900b630941588027059e196c0c781150052173c2ee801b0bb609cc006806105f20a0c30481a2801b000408a800306121de452d8c250222016c0ff82b1004e0b3c32d818f0016006c03785dd0052176c139863b04aa00fc41b81050bc21c7c392871d0dce096430d8bf703460ff439983130ee20332005c00100061de4088830900b630940ff82b1004e0b3c32d818f000a00a403780db026e086c1248417067a0af40518374801303ac273860f0c3600344a280b911c9001e2cc8a93001e2bba002c3bd06b6002c009831d1309000e00182c50452002400f4003800e000408b8111004a01bc001810f000a077c08a802904aa3064075802704ce0074011821d0022039427484e700322fdc30d88e30bf60c5c00a82bd0b56086420c894480470074003800100de007c16183ae803f001c0008111004a00a4002825500de000c0878027048603bc00a401d80020444012802904ce001c08b806f0006043c00281df022a30640758009043a004407284e70c360f6c20b833d0b560af41f2401981d6139c30784e90c1a1a3c006809b119e252c06a894c802316640108363003a006418b8010803b00841af821107f203e4251829910e9004601080eb09d2139c00c860b0c1e00343c1824f05ca128c094890a801b2a2c61088e7095a0d54487400980020444012837d000e01bc001810f000a077c014825505c20b6c2df8489091e0024077828b048500260ab832b017a0b0c16483ba800f0004088802500de000c087800503be00a412a8027022e04541f683d103b5001600080031832045408b80eb00de043c0888025000a087411480090022001c006401981d61a22008c0eb01ca094c1e9816915150036075802106c60a0c03082f90272006432485b30a9d00261bf801b074a039412983d306a60daa003c0010222009402c837d022e0014114821d022a01bc001810f183203ac1ed80a9082e0d4c1ad833d07ca0af400380e507a605a438a40078042260c1af8714800b000c0008111004a00a403782e105b6)) (q (ReplayFast.packedGroup 2 0x136c07583090ef2044402d8c2503fe0ac401382cf0cb6063c002802904aa0874037800b007e001c0108009060e0c5c344800d05260d1410a83a3005a09bc00b400d8d12004c2fd873f0dce1bf4006886912fa22aa006c77312460d4c1324009854e181c1244007801a002c001830900021de4088805b184a) (ReplayFast.packedGroup 1 0x800302a60bcc16184c700de08040b381dd02220324056821a8007000408a800314b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24861 : (runProg 6 (evenMask 217) (s24861,get4 s24861 0) p24861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h56 h63 h64 h69 h84 h90 h94 h96 h100 h110 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24861 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4870,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z803 96),Z6468,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u71 Z2007 71),(R u126 Z3302 126)⟩,⟨⟨Z269,Z5263,Z269,Z269⟩,⟨(R Z1101 u54 54),Z6815,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2232,Z3546⟩,⟨⟨(R u65 Z431 65),Z5766,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z7064,Z1484,Z1484⟩,Z2438,Z3806⟩,⟨⟨Z628,(R Z6100 u55 55),Z628,Z628⟩,⟨(R u100 Z1796 100),(R Z7562 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u56 Z2671 56),Z4554⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4896,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z6592,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u100 Z2067 100),Z3351⟩,⟨⟨(R u7 Z317 7),Z5292,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z6887,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2252,Z3644⟩,⟨⟨Z515,Z5797,Z515,Z515⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7200 u116 116),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R (R Z2480 u46 46) u64 64),Z3860⟩,⟨⟨(R Z674 u46 46),Z6200,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1866 100),(R (R Z7632 u55 55) u116 116),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2876 u120 120) u127 127),Z4654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5005,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z6676,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2126 121),Z3388⟩,⟨⟨(R u7 Z338 7),Z5561,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6911,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u100 Z2282 100),Z3713⟩,⟨⟨Z555,Z5838,Z555,Z555⟩,⟨(R u65 Z1692 65),Z7274,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2542 121),Z3883⟩,⟨⟨(R u7 Z714 7),Z6268,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7793 u55 55),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2958 121),Z4744⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5037,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1070 u69 69),Z6744,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2196,Z3472⟩,⟨⟨(R u71 Z370 71),Z5736,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z6991 u55 55),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,Z2339,Z3763⟩,⟨⟨Z585,Z5988,Z585,Z585⟩,⟨Z1743,(R Z7395 u116 116),Z1743,Z1743⟩,Z2629,Z4094⟩,⟨⟨(R u71 Z751 71),Z6368,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1960,(R (R Z7842 u55 55) u116 116),Z1960,Z1960⟩,(R (R Z3092 u59 59) u64 64),Z4819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z6484,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2016 71),Z3318⟩,⟨⟨(R Z294 u69 69),Z5271,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,(R Z6861 u116 116),Z1108,Z1108⟩,Z2236,Z3586⟩,⟨⟨(R u90 Z469 90),Z5774,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1496 u94 94),Z7163,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2450 u127 127),Z3826⟩,⟨⟨Z638,Z6120,Z638,Z638⟩,⟨Z1817,Z7601,Z1817,Z1817⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4571⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4929,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 (R u84 Z901 84) 90),Z6608,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,Z2083,Z3357⟩,⟨⟨(R u71 Z322 71),(R Z5299 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z6892,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2261,Z3651⟩,⟨⟨Z541,(R Z5803 u117 117),Z541,Z541⟩,⟨(R u96 Z1652 96),(R Z7225 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2498,Z3866⟩,⟨⟨Z679,Z6220,Z679,Z679⟩,⟨(R (R u100 Z1870 100) u116 116),Z7663,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z4667⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5012,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z6692,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,Z2151,Z3427⟩,⟨⟨(R u7 Z342 7),Z5567,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6920,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,Z2287,Z3719⟩,⟨⟨(R u28 Z560 28),(R Z5848 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1700 65),(R Z7285 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2570,Z3974⟩,⟨⟨(R u7 Z722 7),Z6284,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,Z7809,Z1924,Z1924⟩,(R u121 Z2962 121),Z4749⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5045,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6756,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z2212 u59 59),Z3500⟩,⟨⟨(R u1 Z392 1),Z5745,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z7030 u55 55),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,(R Z2346 u110 110),Z3778⟩,⟨⟨(R Z598 u92 92),Z6029,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1753 100),Z7464,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2652,Z4221⟩,⟨⟨(R Z779 u32 32),Z6404,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1971 u110 110),(R Z7849 u116 116),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),Z4853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z6512,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2022 71),Z3324⟩,⟨⟨(R Z298 u69 69),Z5278,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1124 u94 94),(R Z6879 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2240,Z3595⟩,⟨⟨(R u90 Z480 90),Z5781,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u62 Z1510 62),(R (R Z7172 u55 55) u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2454,Z3830⟩,⟨⟨(R Z649 u69 69),Z6148,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u100 Z1849 100),(R Z7616 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u126 Z2815 126),Z4598⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4933 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z6636,Z917,Z917⟩,(R u57 Z2102 57),Z3375⟩,⟨⟨(R u71 Z330 71),(R Z5308 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z6896,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 Z2273 100),Z3675⟩,⟨⟨Z546,Z5817,Z546,Z546⟩,⟨(R u96 (R Z1656 u94 94) 96),Z7259,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R Z2503 u110 110),Z3875⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6232 u55 55),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1888,(R Z7686 u55 55),Z1888,Z1888⟩,(R u57 Z2945 57),(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R (R Z6712 u55 55) u116 116),Z1027,Z1027⟩,Z2177,Z3446⟩,⟨⟨(R u71 Z362 71),Z5579,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6955,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2308,Z3738⟩,⟨⟨Z564,Z5926,Z564,Z564⟩,⟨Z1706,(R Z7290 u116 116),Z1706,Z1706⟩,(R Z2585 u54 54),Z4010⟩,⟨⟨(R u71 Z736 71),Z6304,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1937,(R (R Z7817 u55 55) u116 116),Z1937,Z1937⟩,(R u62 (R u57 Z2970 57) 62),Z4776⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5226,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z6761,Z1079,Z1079⟩,Z2221,Z3517⟩,⟨⟨(R u65 Z415 65),Z5755,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R Z7034 u116 116),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32),(R (R u28 (R (R Z1420 u20 20) u26 26) 28) u32 32)⟩,(R u63 Z2404 63),Z3786⟩,⟨⟨Z609,Z6052,Z609,Z609⟩,⟨(R Z1787 u36 36),(R Z7482 u55 55),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2658,Z4231⟩,⟨⟨(R u96 Z787 96),Z6428,(R u96 Z787 96),(R u96 Z787 96)⟩,(R Z1976 u110 110),(R u126 Z3195 126),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z6576,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u56 Z2044 56),Z3333⟩,⟨⟨(R u7 Z308 7),Z5286,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R (R Z6883 u55 55) u116 116),Z1129,Z1129⟩,Z2245,Z3620⟩,⟨⟨(R u90 Z485 90),Z5791,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z7194,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,Z2472,Z3837⟩,⟨⟨Z653,Z6176,Z653,Z653⟩,⟨(R u100 Z1857 100),(R Z7628 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4622⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4973,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u91 91),Z6660,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u121 Z2119 121),Z3382⟩,⟨⟨Z334,Z5551,Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z6900 u55 55),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2277 100),Z3707⟩,⟨⟨Z551,Z5823,Z551,Z551⟩,⟨(R u1 Z1666 1),(R Z7264 u55 55),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2509 57),Z3879⟩,⟨⟨Z705,Z6248,Z705,Z705⟩,⟨Z1898,(R Z7729 u55 55),Z1898,Z1898⟩,(R u121 Z2954 121),(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z6726,Z1046,Z1046⟩,(R (R Z2187 u110 110) u122 122),Z3456⟩,⟨⟨(R u71 Z366 71),(R Z5721 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1322 90),(R Z6980 u116 116),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R (R Z2319 u46 46) u61 61),Z3758⟩,⟨⟨Z576,Z5964,Z576,Z576⟩,⟨(R Z1735 u36 36),Z7373,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2610 u116 116) u122 122),Z4026⟩,⟨⟨(R u71 Z745 71),Z6328,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1951,(R (R Z7832 u55 55) u116 116),Z1951,Z1951⟩,(R u121 Z3058 121),(R Z4780 u117 117)⟩⟩,⟨⟨⟨Z247,Z5230,Z247,Z247⟩,⟨Z1088,Z6789,Z1088,Z1088⟩,Z2225,Z3524⟩,⟨⟨(R u65 Z424 65),Z5761,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z7040,Z1464,Z1464⟩,Z2423,Z3795⟩,⟨⟨Z621,Z6076,Z621,Z621⟩,⟨Z1791,Z7508,Z1791,Z1791⟩,(R Z2663 u116 116),(R Z4406 u117 117)⟩,⟨⟨Z797,(R Z6448 u55 55),Z797,Z797⟩,(R u7 Z1986 7),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R Z4864 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4871,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z804 96),Z6472,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u71 Z2010 71),(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z270,Z5266,Z270,Z270⟩,⟨(R Z1102 u54 54),(R Z6817 u55 55),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2233,Z3547⟩,⟨⟨Z436,Z5768,Z436,Z436⟩,⟨Z1485,Z7077,Z1485,Z1485⟩,Z2440,Z3808⟩,⟨⟨Z629,Z6104,Z629,Z629⟩,⟨(R u100 Z1797 100),(R Z7565 u55 55),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u56 Z2677 56),Z4562⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4899 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u84 Z892 84) 90),(R Z6596 u116 116),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,(R u100 Z2069 100),Z3352⟩,⟨⟨(R u71 Z319 71),(R Z5294 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z6888,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2254,Z3645⟩,⟨⟨Z523,(R Z5798 u117 117),Z523,Z523⟩,⟨(R u96 Z1640 96),Z7220,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2485,Z3861⟩,⟨⟨(R Z675 u46 46),Z6208,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7639,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R (R Z2877 u117 117) u127 127),Z4655⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5006,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z6680,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u121 Z2128 121),Z3390⟩,⟨⟨(R u7 Z339 7),(R Z5562 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6912,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,(R u100 Z2283 100),Z3715⟩,⟨⟨(R u28 Z556 28),(R Z5839 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1694 65),Z7275,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121),Z3884⟩,⟨⟨(R u7 Z716 7),Z6272,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z7795 u55 55),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u121 Z2959 121),Z4745⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5038 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6749,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2198,Z3489⟩,⟨⟨Z386,Z5738,Z386,Z386⟩,⟨(R u28 (R u27 Z1343 27) 28),Z7005,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,(R Z2342 u110 110),Z3764⟩,⟨⟨(R Z593 u92 92),Z6016,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1749 100),(R Z7396 u55 55),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2634 u55 55) u59 59),Z4103⟩,⟨⟨Z754,Z6380,Z754,Z754⟩,⟨Z1962,(R Z7845 u55 55),Z1962,Z1962⟩,(R (R Z3118 u116 116) u122 122),Z4820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z6492 u55 55),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2018 71),Z3319⟩,⟨⟨(R Z295 u69 69),(R Z5273 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,Z6866,Z1114,Z1114⟩,Z2237,Z3589⟩,⟨⟨(R u90 Z472 90),(R Z5775 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1497 u94 94),Z7164,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2451 u127 127),Z3827⟩,⟨⟨Z641,Z6124,Z641,Z641⟩,⟨(R u100 Z1845 100),Z7602,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z4582⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4930,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 (R u84 Z904 84) 90),Z6620,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,(R u57 Z2086 57),Z3359⟩,⟨⟨(R u71 Z327 71),Z5301,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z6893,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u100 Z2270 100),Z3663⟩,⟨⟨(R Z543 u91 91),Z5805,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z7226 u55 55),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2500,Z3868⟩,⟨⟨Z680,Z6221,Z680,Z680⟩,⟨Z1871,Z7682,Z1871,Z1871⟩,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),Z4674⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z6700 u55 55),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,(R Z2157 u46 46),Z3441⟩,⟨⟨(R u7 Z343 7),(R Z5568 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z6928,Z1235,Z1235⟩,(R u100 Z2288 100),Z3733⟩,⟨⟨Z561,Z5855,Z561,Z561⟩,⟨(R u65 Z1701 65),Z7287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2576,Z3982⟩,⟨⟨(R u7 Z723 7),(R Z6288 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,(R Z7811 u55 55),Z1925,Z1925⟩,(R u121 Z2963 121),Z4770⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5049,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1076,Z6757,Z1076,Z1076⟩,Z2217,Z3501⟩,⟨⟨(R u1 Z398 1),(R Z5748 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1352 27),Z7031,(R u27 Z1352 27),(R u27 Z1352 27)⟩,Z2347,Z3780⟩,⟨⟨Z599,Z6032,Z599,Z599⟩,⟨(R u100 Z1754 100),Z7465,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2655,Z4222⟩,⟨⟨Z780,Z6408,Z780,Z780⟩,⟨(R Z1972 u110 110),(R Z7850 u55 55),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 (R u121 Z3156 121) 126),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z6516,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2023 71),Z3326⟩,⟨⟨(R u7 Z304 7),Z5279,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),(R Z6880 u55 55),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2241,Z3596⟩,⟨⟨Z481,(R Z5784 u117 117),Z481,Z481⟩,⟨(R u62 Z1520 62),Z7176,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2459,Z3831⟩,⟨⟨(R Z650 u69 69),Z6152,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1851 100),(R Z7622 u55 55),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u126 Z2816 126),Z4602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4935,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z6644,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2112 121),Z3376⟩,⟨⟨(R u71 Z331 71),Z5540,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z6897,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2274,Z3677⟩,⟨⟨Z547,Z5818,Z547,Z547⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z7261,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,(R Z2504 u110 110),Z3876⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6236,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1893,(R (R Z7687 u55 55) u116 116),Z1893,Z1893⟩,(R u57 Z2946 57),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z6713,Z1032,Z1032⟩,(R (R Z2183 u110 110) u122 122),Z3447⟩,⟨⟨(R u71 Z363 71),(R Z5582 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6957 u116 116),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2310,Z3739⟩,⟨⟨(R u28 Z565 28),Z5930,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1712,(R (R Z7292 u55 55) u116 116),Z1712,Z1712⟩,(R Z2586 u54 54),Z4014⟩,⟨⟨(R u71 Z739 71),Z6308,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1946 u46 46),(R Z7822 u55 55),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u62 (R u57 Z2971 57) 62),Z4777⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1081,(R Z6762 u116 116),Z1081,Z1081⟩,Z2222,Z3519⟩,⟨⟨(R u65 Z418 65),Z5756,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z7035 u55 55),Z1447,Z1447⟩,(R u63 Z2407 63),Z3787⟩,⟨⟨Z615,Z6056,Z615,Z615⟩,⟨(R Z1788 u36 36),(R Z7484 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2660 u116 116),Z4235⟩,⟨⟨(R u96 Z790 96),Z6432,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1977,(R u126 Z3197 126),Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4890 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z6580,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2052 u36 36),Z3335⟩,⟨⟨(R u7 Z314 7),Z5287,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z6884,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2246,Z3632⟩,⟨⟨(R u90 Z486 90),(R Z5792 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z7195,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,(R (R Z2475 u46 46) u64 64),Z3854⟩,⟨⟨Z654,Z6184,Z654,Z654⟩,⟨(R u100 Z1859 100),(R Z7629 u55 55),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4631⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4974,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),Z6664,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2121 121),Z3384⟩,⟨⟨(R u7 Z335 7),Z5553,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z6902,Z1177,Z1177⟩,(R u100 Z2279 100),Z3708⟩,⟨⟨(R u28 Z552 28),Z5826,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1668 1),Z7266,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2512 57),Z3880⟩,⟨⟨(R u7 Z707 7),Z6252,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1899,(R Z7731 u55 55),Z1899,Z1899⟩,(R u121 Z2955 121),Z4734⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5029,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,Z6731,Z1047,Z1047⟩,(R (R Z2188 u110 110) u122 122),Z3458⟩,⟨⟨(R u71 Z367 71),Z5723,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z6987,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,(R (R Z2320 u46 46) u61 61),Z3759⟩,⟨⟨Z577,Z5968,Z577,Z577⟩,⟨(R u100 Z1739 100),(R Z7375 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2613,Z4030⟩,⟨⟨(R u71 Z746 71),Z6332,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1953,Z7837,Z1953,Z1953⟩,(R (R Z3069 u91 91) u127 127),Z4782⟩⟩,⟨⟨⟨Z264,(R Z5231 u117 117),Z264,Z264⟩,⟨(R Z1098 u54 54),Z6790,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2226,Z3531⟩,⟨⟨(R u65 Z427 65),Z5762,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u61 61),Z7044,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2428,Z3801⟩,⟨⟨Z623,Z6080,Z623,Z623⟩,⟨(R u100 Z1792 100),(R Z7510 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2664 u116 116),Z4414⟩,⟨⟨(R u96 Z798 96),Z6452,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u7 Z1990 7),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4872 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z806,Z6476,Z806,Z806⟩,(R u71 Z2012 71),(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z288,Z5268,Z288,Z288⟩,⟨Z1103,Z6857,Z1103,Z1103⟩,Z2234,Z3548⟩,⟨⟨Z440,Z5769,Z440,Z440⟩,⟨Z1487,Z7078,Z1487,Z1487⟩,(R Z2448 u127 127),Z3809⟩,⟨⟨Z631,Z6108,Z631,Z631⟩,⟨(R u100 Z1799 100),(R (R Z7566 u55 55) u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2690 u20 20) u36 36),Z4566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4927,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z895 90),(R Z6600 u55 55),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u100 Z2074 100),Z3353⟩,⟨⟨(R u71 Z320 71),Z5296,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z6889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2255,Z3647⟩,⟨⟨Z526,Z5800,Z526,Z526⟩,⟨(R u96 Z1641 96),Z7223,(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2487,Z3862⟩,⟨⟨(R Z676 u46 46),Z6212,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7641 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u56 Z2897 56),(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5008 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z6684 u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,Z2136,Z3422⟩,⟨⟨(R u7 Z340 7),Z5564,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6913,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,(R u100 Z2285 100),Z3716⟩,⟨⟨Z557,Z5841,Z557,Z557⟩,⟨(R u65 Z1695 65),(R Z7277 u55 55),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121),Z3885⟩,⟨⟨(R u7 Z719 7),Z6276,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z7796 u55 55) u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2960 121),Z4746⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5040,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1073 u69 69) u117 117),Z6751,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2200,Z3493⟩,⟨⟨Z387,Z5741,Z387,Z387⟩,⟨(R u28 (R u27 Z1346 27) 28),Z7012,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,(R Z2344 u110 110),Z3775⟩,⟨⟨(R Z596 u92 92),(R Z6024 u116 116),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1750 100),(R Z7443 u55 55),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2635 u55 55) u59 59),Z4114⟩,⟨⟨Z758,Z6392,Z758,Z758⟩,⟨Z1963,(R Z7846 u116 116),Z1963,Z1963⟩,(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z4822 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4879 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z6500,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2019 71),Z3320⟩,⟨⟨(R Z296 u69 69),Z5275,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1118,(R Z6868 u55 55),Z1118,Z1118⟩,Z2238,Z3591⟩,⟨⟨(R u90 Z476 90),Z5777,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1498 u94 94),Z7167,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R Z2452 u127 127),Z3828⟩,⟨⟨(R Z646 u69 69),Z6136,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1846 100),(R Z7603 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),Z4590⟩⟩,⟨⟨⟨Z35,Z4931,Z35,Z35⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z6628 u55 55),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,(R u57 Z2089 57),Z3372⟩,⟨⟨(R u71 Z328 71),(R Z5303 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z6894,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2271,Z3666⟩,⟨⟨(R Z544 u91 91),Z5809,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z7257,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R Z2501 u110 110),Z3873⟩,⟨⟨Z683,Z6224,Z683,Z683⟩,⟨Z1879,(R Z7683 u116 116),Z1879,Z1879⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),Z4675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z6704 u116 116),Z1023,Z1023⟩,(R Z2159 u46 46),Z3443⟩,⟨⟨(R u7 Z344 7),Z5572,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6942,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2291,Z3735⟩,⟨⟨(R u28 Z562 28),(R Z5858 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1703 65),(R Z7288 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2581 u54 54),Z3994⟩,⟨⟨(R u7 Z725 7),(R Z6292 u55 55),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z7812,Z1928,Z1928⟩,(R (R u121 Z2964 121) u122 122),Z4774⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z5052 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1077,Z6759,Z1077,Z1077⟩,Z2219,Z3505⟩,⟨⟨(R u1 Z404 1),Z5753,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u27 Z1358 27),(R Z7032 u116 116),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2401,Z3782⟩,⟨⟨Z602,Z6036,Z602,Z602⟩,⟨Z1763,(R Z7466 u116 116),Z1763,Z1763⟩,Z2656,Z4226⟩,⟨⟨(R Z782 u32 32),Z6416,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1974 u110 110),(R (R Z7851 u55 55) u116 116),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 (R u121 Z3157 121) 126),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4885 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z6524,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2024,Z3328⟩,⟨⟨(R u7 Z305 7),(R Z5281 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),(R Z6881 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2242,Z3602⟩,⟨⟨(R u90 Z482 90),Z5789,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1521 u26 26) u32 32),Z7189,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,Z2461,Z3833⟩,⟨⟨(R Z651 u69 69),(R Z6168 u55 55),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1853 100),(R Z7625 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2818 126),Z4603⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4969,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R Z6652 u55 55),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2115 121),Z3378⟩,⟨⟨(R u71 Z332 71),Z5545,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z6898,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2275,Z3689⟩,⟨⟨Z548,(R Z5819 u117 117),Z548,Z548⟩,⟨Z1659,Z7262,Z1659,Z1659⟩,(R Z2506 u110 110),Z3877⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6240,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1895,Z7727,Z1895,Z1895⟩,(R u57 Z2947 57),Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5023,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,Z6723,Z1038,Z1038⟩,(R (R Z2185 u110 110) u122 122),Z3452⟩,⟨⟨(R u71 Z364 71),Z5711,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z6967,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2316 u46 46) u61 61),Z3754⟩,⟨⟨(R u28 Z566 28),Z5934,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1729,Z7303,Z1729,Z1729⟩,(R (R Z2607 u116 116) u122 122),Z4018⟩,⟨⟨(R u71 Z740 71),Z6316,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7829 u55 55),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3046 121),Z4778⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5228,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z6780,Z1082,Z1082⟩,Z2223,Z3521⟩,⟨⟨(R u65 Z421 65),(R Z5757 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1455,(R (R Z7036 u55 55) u116 116),Z1455,Z1455⟩,(R u63 Z2413 63),Z3789⟩,⟨⟨Z618,Z6060,Z618,Z618⟩,⟨(R Z1789 u36 36),(R Z7486 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2661 u116 116),Z4246⟩,⟨⟨(R u96 Z794 96),Z6436,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u7 Z1981 7),(R u126 Z3201 126),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4892,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z6584,Z864,Z864⟩,(R u100 Z2057 100),Z3337⟩,⟨⟨(R u7 Z315 7),(R Z5288 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z6885,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2248,Z3633⟩,⟨⟨Z488,Z5794,Z488,Z488⟩,⟨(R u96 Z1581 96),Z7198,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2477 u46 46) u64 64),Z3858⟩,⟨⟨Z657,Z6188,Z657,Z657⟩,⟨(R u100 Z1862 100),(R Z7630 u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R Z2874 u117 117) u120 120),Z4642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4975 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z6668 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2123 121),Z3385⟩,⟨⟨(R u7 Z336 7),Z5559,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z6908,Z1182,Z1182⟩,Z2280,Z3710⟩,⟨⟨Z553,Z5830,Z553,Z553⟩,⟨(R u1 Z1672 1),Z7267,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2518 57),Z3881⟩,⟨⟨(R u7 Z710 7),Z6260,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1902,Z7791,Z1902,Z1902⟩,(R u121 Z2956 121),Z4737⟩⟩,⟨⟨⟨Z141,Z5034,Z141,Z141⟩,⟨Z1049,Z6733,Z1049,Z1049⟩,Z2189,Z3469⟩,⟨⟨(R u71 Z368 71),Z5725,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z6988,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,Z2334,Z3760⟩,⟨⟨Z579,Z5972,Z579,Z579⟩,⟨(R u100 Z1740 100),Z7392,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2617,Z4031⟩,⟨⟨(R u71 Z748 71),Z6336,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1954,(R Z7839 u55 55),Z1954,Z1954⟩,Z3071,Z4816⟩⟩,⟨⟨⟨Z267,Z5233,Z267,Z267⟩,⟨(R Z1099 u54 54),(R Z6791 u116 116),(R Z1099 u54 54),(R Z1099 u54 54)⟩,Z2228,Z3534⟩,⟨⟨(R u65 Z428 65),Z5763,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u61 61),Z7048,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2429,Z3803⟩,⟨⟨Z624,Z6084,Z624,Z624⟩,⟨(R u100 Z1793 100),Z7518,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u56 Z2667 56),Z4535⟩,⟨⟨(R u96 Z800 96),Z6460,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u7 Z1992 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z6480,Z811,Z811⟩,(R u71 Z2013 71),Z3317⟩,⟨⟨Z293,Z5270,Z293,Z293⟩,⟨Z1105,Z6858,Z1105,Z1105⟩,Z2235,Z3585⟩,⟨⟨Z453,Z5772,Z453,Z453⟩,⟨(R Z1495 u94 94),Z7079,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2449,Z3823⟩,⟨⟨Z635,Z6112,Z635,Z635⟩,⟨Z1805,Z7598,Z1805,Z1805⟩,Z2738,Z4570⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4928,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z899 90),Z6604,(R u90 Z899 90),(R u90 Z899 90)⟩,(R Z2080 u120 120),Z3355⟩,⟨⟨(R u71 Z321 71),Z5298,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z6890,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2258,Z3649⟩,⟨⟨(R Z540 u91 91),Z5802,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1642 96),Z7224,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2489,Z3863⟩,⟨⟨(R Z677 u46 46),Z6216,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z7659 u55 55),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),Z4666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z6688 u55 55),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,Z2138,Z3425⟩,⟨⟨(R u7 Z341 7),Z5566,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1222 96),(R Z6915 u116 116),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u100 Z2286 100),Z3718⟩,⟨⟨(R u28 Z558 28),Z5845,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1698 65),Z7278,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2556 u117 117),Z3955⟩,⟨⟨(R u7 Z720 7),Z6280,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1923 u69 69) u117 117),Z7804,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2961 121),(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5042,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6755,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2207,Z3498⟩,⟨⟨(R u1 Z389 1),(R Z5743 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z7014 u116 116),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,(R Z2345 u110 110),Z3776⟩,⟨⟨(R Z597 u92 92),(R Z6028 u55 55),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1751 100),Z7463,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2651,Z4210⟩,⟨⟨Z771,(R Z6400 u55 55),Z771,Z771⟩,⟨Z1966,(R (R Z7848 u55 55) u116 116),Z1966,Z1966⟩,(R (R Z3120 u92 92) u122 122),Z4824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z6508,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2021 71),Z3322⟩,⟨⟨(R Z297 u69 69),Z5277,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),Z6869,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2239,Z3594⟩,⟨⟨(R u90 Z478 90),(R Z5779 u117 117),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u62 Z1509 62),(R Z7168 u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2453 u127 127),Z3829⟩,⟨⟨(R Z647 u69 69),Z6144,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u100 Z1848 100),Z7614,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2744 u54 54) u61 61),Z4594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4932,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z6632,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u57 Z2095 57),Z3373⟩,⟨⟨(R u71 Z329 71),Z5305,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z6895,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2272,Z3671⟩,⟨⟨(R Z545 u91 91),(R Z5812 u117 117),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z7258,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R Z2502 u110 110),Z3874⟩,⟨⟨Z689,(R Z6228 u116 116),Z689,Z689⟩,⟨Z1885,(R Z7684 u55 55),Z1885,Z1885⟩,(R u57 Z2935 57),Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,(R Z6708 u55 55),Z1025,Z1025⟩,(R Z2162 u46 46),Z3445⟩,⟨⟨(R u71 Z361 71),Z5575,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6943,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2295,Z3737⟩,⟨⟨(R u28 Z563 28),(R Z5864 u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1704 65),(R Z7289 u55 55),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2582 u54 54),Z4006⟩,⟨⟨(R u71 Z733 71),Z6300,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1931,(R Z7816 u55 55),Z1931,Z1931⟩,(R u62 (R u57 Z2966 57) 62),Z4775⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z5225,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1078,Z6760,Z1078,Z1078⟩,Z2220,Z3506⟩,⟨⟨(R u1 Z405 1),Z5754,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 (R u27 Z1404 27) 28),(R Z7033 u55 55),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,Z2402,Z3784⟩,⟨⟨Z606,Z6040,Z606,Z606⟩,⟨Z1765,(R Z7467 u55 55),Z1765,Z1765⟩,Z2657,Z4230⟩,⟨⟨(R Z783 u32 32),Z6424,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1975 u110 110),(R (R Z7852 u55 55) u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4887,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z6532 u55 55),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2030,Z3331⟩,⟨⟨(R u7 Z306 7),Z5283,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R Z6882 u55 55),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2243,Z3613⟩,⟨⟨(R u90 Z483 90),Z5790,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1553,Z7193,Z1553,Z1553⟩,Z2463,Z3835⟩,⟨⟨Z652,Z6172,Z652,Z652⟩,⟨(R u100 Z1855 100),Z7627,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R Z2821 u117 117) u120 120),Z4614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4972,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z6656,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u121 Z2117 121),Z3380⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5549,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1174 71),(R Z6899 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u100 Z2276 100),Z3690⟩,⟨⟨(R u28 Z549 28),Z5821,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1663 1),(R Z7263 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2507,Z3878⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6244,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1897,(R Z7728 u116 116),Z1897,Z1897⟩,(R (R (R u57 Z2948 57) u59 59) u61 61),Z4703⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5025 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z6725,Z1044,Z1044⟩,(R Z2186 u122 122),Z3455⟩,⟨⟨(R u71 Z365 71),Z5715,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z6978,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2318 u46 46) u61 61),Z3756⟩,⟨⟨Z573,(R Z5950 u55 55),Z573,Z573⟩,⟨(R Z1734 u36 36),Z7340,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2608 u116 116) u122 122),Z4022⟩,⟨⟨(R u71 Z742 71),Z6324,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7831 u55 55),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3047 121),Z4779⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5229,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1087,Z6785,Z1087,Z1087⟩,Z2224,Z3522⟩,⟨⟨(R u65 Z422 65),Z5759,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z7038,Z1461,Z1461⟩,(R u63 Z2415 63),Z3793⟩,⟨⟨Z620,Z6068,Z620,Z620⟩,⟨(R Z1790 u36 36),(R (R Z7488 u55 55) u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2662 u116 116),Z4403⟩,⟨⟨(R u96 Z796 96),Z6440,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u7 Z1984 7),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4894 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z6588,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,(R u100 Z2061 100),Z3341⟩,⟨⟨(R u7 Z316 7),Z5290,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z6886,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2249,Z3642⟩,⟨⟨(R u27 Z503 27),Z5796,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u96 Z1582 96),Z7199,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2479 u64 64),Z3859⟩,⟨⟨Z663,Z6192,Z663,Z663⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z7631 u55 55),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4650⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4977,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R Z6672 u55 55),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2125 121),Z3386⟩,⟨⟨(R u7 Z337 7),Z5560,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1198 56),Z6909,(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2281,Z3712⟩,⟨⟨(R u28 Z554 28),(R Z5833 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1689 65),Z7268,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2535 121),Z3882⟩,⟨⟨(R u7 Z713 7),Z6264,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1908,(R Z7792 u116 116),Z1908,Z1908⟩,(R u121 Z2957 121),Z4741⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5036,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1054,Z6743,Z1054,Z1054⟩,Z2194,Z3471⟩,⟨⟨(R u71 Z369 71),Z5730,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z6990 u116 116),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2336,Z3762⟩,⟨⟨Z583,Z5980,Z583,Z583⟩,⟨(R u100 Z1741 100),(R Z7393 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2623,Z4042⟩,⟨⟨(R u71 Z749 71),(R Z6348 u55 55),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1957,(R Z7840 u116 116),Z1957,Z1957⟩,(R u28 Z3091 28),Z4818⟩⟩,⟨⟨⟨Z268,Z5262,Z268,Z268⟩,⟨(R Z1100 u54 54),Z6809,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2230,Z3545⟩,⟨⟨(R u65 Z430 65),(R Z5764 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u61 61),Z7049,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2431,Z3805⟩,⟨⟨Z625,Z6092,Z625,Z625⟩,⟨(R u100 Z1794 100),(R Z7520 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2668,Z4546⟩,⟨⟨(R u96 Z801 96),Z6464,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u7 Z1995 7),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z4869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24861 ok24861)
