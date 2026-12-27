import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s23036 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 1130493675550572552) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1433767) (lf 7969759128750899150860) (lf 1433767) (lf 1433767)) (lf 9224371956382669815962) (lf 3391835)) (node (node (lf 1187981) (lf 138000520839200) (lf 1187981) (lf 1187981)) (node (lf 12953542839) (lf 7969741119849947774998) (lf 12953542839) (lf 12953542839)) (lf 1099008066820260004) (lf 136349911810076)) (node (node (lf 981871590655615122) (lf 134704670769240) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1035941177416278210) (lf 891802893152731172) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2007251) (lf 109963645616186)) (node (node (lf 125355869642884) (lf 7305658325498614562824) (lf 125355869642884) (lf 125355869642884)) (lf 981901281160872082) (lf 210015244697710) (lf 116561118134336))) (node (node (node (lf 9463472261) (lf 1130484879725854732) (lf 9463472261) (lf 9463472261)) (node (lf 3959840787) (lf 7231817312605183361044) (lf 3959840787) (lf 3959840787)) (lf 1826911) (lf 3424615)) (node (node (lf 7748434236364146507923) (lf 1103500666968145956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864793395251757214) (lf 882790193923620890) (lf 864793395251757214) (lf 864793395251757214)) (lf 1108016365720846534) (lf 125354795368476)) (node (node (lf 846763051944411276) (lf 6124985639985762959368) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 119310502125765) (lf 891803992664358950) (lf 119310502125765) (lf 119310502125765)) (lf 2040053) (lf 125357748158536)) (node (node (lf 3288637449) (lf 8781442887394336833544) (lf 3288637449) (lf 3288637449)) (lf 9003002017000365523092) (lf 3178765) (lf 8265123239698251857992))) (node (node (node (lf 13422895236) (lf 1130494775867523092) (lf 13422895236) (lf 13422895236)) (node (lf 16577405111) (lf 738671709728833556) (lf 16577405111) (lf 16577405111)) (lf 9371954918371161129118) (lf 3187075)) (node (node (lf 10604437650) (lf 137999850209318) (lf 10604437650) (lf 10604437650)) (node (lf 5033730115) (lf 91266444738592) (lf 5033730115) (lf 5033730115)) (lf 7449976875) (lf 123156845821996)) (node (node (lf 1302679) (lf 7305586267904576503816) (lf 1302679) (lf 1302679)) (node (lf 119860593516738) (lf 972874283515314224) (lf 119860593516738) (lf 119860593516738)) (lf 16712130743) (lf 139652204838996)) (node (node (lf 26941055131685) (lf 909801898499457032) (lf 26941055131685) (lf 26941055131685)) (lf 8120901705) (lf 3277089) (lf 126458870415456))) (node (node (node (lf 1302673) (lf 1130514567211335702) (lf 1302673) (lf 1302673)) (node (lf 16644571321) (lf 8781650059574266019860) (lf 16644571321) (lf 16644571321)) (lf 827491) (lf 6715389547731715719196)) (node (node (lf 1261056276323024904) (lf 1130534360165761072) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 125908377182403) (lf 7305658340891777351716) (lf 125908377182403) (lf 125908377182403)) (lf 17114718439) (lf 126455380754476)) (node (node (lf 12013854883) (lf 882780298318970888) (lf 12013854883) (lf 12013854883)) (node (lf 16040845519) (lf 891820485338775620) (lf 16040845519) (lf 16040845519)) (lf 2056411) (lf 116560447045686)) (node (node (lf 8707655931444491223180) (lf 8191020978444014092300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 136354476007636) (lf 3440961) (lf 9150621008329054142554)))) (node (node (node (node (lf 1335443) (lf 134702523547656) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 999900281742016524) (lf 4362477613) (lf 4362477613)) (lf 6241869853) (lf 3277151)) (node (node (lf 1204243) (lf 138003205521440) (lf 1204243) (lf 1204243)) (node (lf 12953510063) (lf 7969786155846221561878) (lf 12953510063) (lf 12953510063)) (lf 1892455) (lf 105563585773596)) (node (node (lf 1286173) (lf 134706147213416) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 828759099599880230) (lf 1646665) (lf 1646665)) (lf 2023635) (lf 126456320278586)) (node (node (lf 127005875364007) (lf 8781397851398063046664) (lf 127005875364007) (lf 127005875364007)) (lf 121510599237843) (lf 17114783967) (lf 8265096213702441074752))) (node (node (node (lf 10000375941) (lf 137998104789004) (lf 10000375941) (lf 10000375941)) (node (lf 12550824099) (lf 693635713455046676) (lf 12550824099) (lf 12550824099)) (lf 8523604059) (lf 3441003)) (node (node (lf 117108525670547) (lf 1130534359360454692) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019870683611294) (lf 999900282681540634) (lf 1144019870683611294) (lf 1144019870683611294)) (lf 1108016365720617126) (lf 9150566931048665137180)) (node (node (lf 8117414155484147122316) (lf 7305577260705321746440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119310502125705) (lf 999890383721447462) (lf 119310502125705) (lf 119310502125705)) (lf 8523817079) (lf 1736788)) (node (node (lf 1333122667527847972) (lf 101164197412872) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 5973270551) (lf 3162383) (lf 9150593976835685220424))) (node (node (node (lf 9887652997286160605188) (lf 134700107366420) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282388631) (lf 747678908983590932) (lf 12282388631) (lf 12282388631)) (lf 53332690051161) (lf 3416479)) (node (node (lf 2214780949) (lf 138001058709546) (lf 2214780949) (lf 2214780949)) (node (lf 14161584323) (lf 118759604551712) (lf 14161584323) (lf 14161584323)) (lf 1630363545496207402) (lf 139649520484396)) (node (node (lf 6509830173) (lf 675614717875765256) (lf 6509830173) (lf 6509830173)) (node (lf 7449731147) (lf 972886383511928902) (lf 7449731147) (lf 7449731147)) (lf 1144050661371723958) (lf 136354072559706)) (node (node (lf 97318390292645) (lf 8781650052977196253192) (lf 97318390292645) (lf 97318390292645)) (lf 66526963769429) (lf 3457321) (lf 136354877866086))) (node (node (node (lf 1695903) (lf 1130534358420930582) (lf 1695903) (lf 1695903)) (node (lf 172627285327898) (lf 891795194289324054) (lf 172627285327898) (lf 172627285327898)) (lf 15369789603) (lf 8486276978811053899804)) (node (node (lf 10404368998033204142098) (lf 138003608961118) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 125908377182341) (lf 828755800930730020) (lf 125908377182341) (lf 125908377182341)) (lf 17114718383) (lf 8265123224305089069100)) (node (node (lf 8338730055520019054755) (lf 74773770272776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646737) (lf 1071964470836527172) (lf 1646737) (lf 1646737)) (lf 2056429) (lf 9150566945342316298294)) (node (node (lf 3288719403) (lf 6125012663782550487052) (lf 3288719403) (lf 3288719403)) (lf 1794139) (lf 3178821) (lf 9150612004428334268512)))) (node (node (node (node (lf 1089541) (lf 1130512367248523272) (lf 1089541) (lf 1089541)) (node (lf 12953460911) (lf 6493929535256949604372) (lf 12953460911) (lf 12953460911)) (lf 12839366271999406669852) (lf 3440993)) (node (node (lf 10403094675) (lf 1103473179177041956) (lf 10403094675) (lf 10403094675)) (node (lf 17114341535) (lf 101165136936982) (lf 17114341535) (lf 17114341535)) (lf 61029808136231) (lf 9371810766343270563868)) (node (node (lf 15944730714125) (lf 630578716770140168) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745223) (lf 792724800862027814) (lf 57730333745223) (lf 57730333745223)) (lf 2056371) (lf 119859653066816)) (node (node (lf 126456052433063) (lf 7305676339897124077576) (lf 126456052433063) (lf 126456052433063)) (lf 117112149942421) (lf 3187075) (lf 119860189937736))) (node (node (node (lf 13221666949) (lf 1130525561656688652) (lf 13221666949) (lf 13221666949)) (node (lf 1396180759362289702) (lf 882786895388737556) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 123710025195679) (lf 3252619)) (node (node (lf 116558702747794) (lf 138001058676774) (lf 116558702747794) (lf 116558702747794)) (node (lf 21475368992) (lf 909817289648668704) (lf 21475368992) (lf 21475368992)) (lf 7047274597) (lf 9371954881531346681884)) (node (node (lf 2214846487) (lf 666607518621007880) (lf 2214846487) (lf 2214846487)) (node (lf 14564270217) (lf 972878685991010346) (lf 14564270217) (lf 14564270217)) (lf 8523800679) (lf 1884262)) (node (node (lf 10994520702001000833058) (lf 8191237149027105013768) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12618104419557378146326) (lf 3227925) (lf 123159530176596))) (node (node (node (lf 95118293049477) (lf 137998775877654) (lf 95118293049477) (lf 95118293049477)) (node (lf 16577388695) (lf 891813891221798932) (lf 16577388695) (lf 16577388695)) (lf 1585320401457348640) (lf 3539325)) (node (node (lf 5972959255) (lf 134701583761450) (lf 5972959255) (lf 5972959255)) (node (lf 15235342531) (lf 107759119400992) (lf 15235342531) (lf 15235342531)) (lf 892973) (lf 8486340038001930223660)) (node (node (lf 87046201075363972919820304) (lf 7231817306008113594376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1695943) (lf 972888582535184458) (lf 1695943) (lf 1695943)) (lf 1693419988264583256) (lf 136354475212896)) (node (node (lf 130303739125901) (lf 6051198665889813790732) (lf 130303739125901) (lf 130303739125901)) (lf 8120967257) (lf 3309873) (lf 8486511196778003169364))) (node (node (node (lf 1140957193) (lf 1130514567479771162) (lf 1140957193) (lf 1140957193)) (node (lf 9224218816401005428890) (lf 6493992586751244533782) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1876069) (lf 105563585773596)) (node (node (lf 102814874558611) (lf 1103490773510832196) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026937276495052932) (lf 7969786163542802956324) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1958065) (lf 105565330604086)) (node (node (lf 10773348923200854310916) (lf 7231862342004387381256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 696403) (lf 999907975907491910) (lf 696403) (lf 696403)) (lf 2007261) (lf 9371972910223507357750)) (node (node (lf 7449468967) (lf 747674506507845644) (lf 7449468967) (lf 7449468967)) (lf 122610379350227) (lf 3391829) (lf 9372063005305799114848)))) (node (node (node (node (lf 2483134469) (lf 1130525561388253192) (lf 2483134469) (lf 2483134469)) (node (lf 12953460881) (lf 8191029990041315360788) (lf 12953460881) (lf 12953460881)) (lf 15101305045) (lf 3391845)) (node (node (lf 12013723795) (lf 1130500274499485732) (lf 12013723795) (lf 12013723795)) (node (lf 17114292399) (lf 972859989864153110) (lf 17114292399) (lf 17114292399)) (lf 127008828350631) (lf 8486403079600620503068)) (node (node (lf 103914386186389) (lf 630578721601978376) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166948361) (lf 1071957877524906022) (lf 48933166948361) (lf 48933166948361)) (lf 9224480056518695862450) (lf 139650862661696)) (node (node (lf 7046750245) (lf 7305703361494888349704) (lf 7046750245) (lf 7046750245)) (lf 121510330671253) (lf 3449251) (lf 8265096218100487585864))) (node (node (node (lf 598025) (lf 1130488178797658132) (lf 598025) (lf 598025)) (node (lf 101717107957927) (lf 6125057704176870785044) (lf 101717107957927) (lf 101717107957927)) (lf 140202699612319) (lf 3449251)) (node (node (lf 1237015) (lf 1130514568285077542) (lf 1237015) (lf 1237015)) (node (lf 12953526449) (lf 792724797103849504) (lf 12953526449) (lf 12953526449)) (lf 66527500738633) (lf 105564659515436)) (node (node (lf 6375596055) (lf 6124994647185017716744) (lf 6375596055) (lf 6375596055)) (node (lf 119860593516738) (lf 999892582744703018) (lf 119860593516738) (lf 119860593516738)) (lf 7986798647) (lf 123159530176596)) (node (node (lf 102266259734699) (lf 7969885227341442498568) (lf 102266259734699) (lf 102266259734699)) (lf 729173) (lf 3195163) (lf 139652204838996))) (node (node (node (lf 94568470151309) (lf 1130496975025029142) (lf 94568470151309) (lf 94568470151309)) (node (lf 136352328261814) (lf 891794097059708948) (lf 136352328261814) (lf 136352328261814)) (lf 15101305049) (lf 3441023)) (node (node (lf 5972860937) (lf 1130514568956166192) (lf 5972860937) (lf 5972860937)) (node (lf 55531042054213) (lf 118754235842592) (lf 55531042054213) (lf 55531042054213)) (lf 15906676909) (lf 116559775957036)) (node (node (lf 11476967587) (lf 738665108095631368) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 1071975470918910040) (lf 14966972619) (lf 14966972619)) (lf 136905708437688) (lf 139653278580836)) (node (node (lf 103915460010125) (lf 828743704692031500) (lf 103915460010125) (lf 103915460010125)) (lf 136903762026697) (lf 3391803) (lf 8412724223781565628506))) (node (node (node (lf 3288473609) (lf 137999715434528) (lf 3288473609) (lf 3288473609)) (node (lf 12953559213) (lf 738672809240461334) (lf 12953559213) (lf 12953559213)) (lf 107598678076773038304034852) (lf 119857237147676)) (node (node (lf 120407194820755) (lf 1103512763877933126) (lf 120407194820755) (lf 120407194820755)) (node (lf 12027736546106405347394) (lf 972878685588357156) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 679987) (lf 125356540198966)) (node (node (lf 125355869642914) (lf 8781388844198808289288) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916739) (lf 999917871512141912) (lf 14295916739) (lf 14295916739)) (lf 1810621) (lf 125356808634426)) (node (node (lf 16040468655) (lf 7969732107153134878732) (lf 16040468655) (lf 16040468655)) (lf 9224371956933029675210) (lf 3408215) (lf 1130488177992351752))))) (node (node (node (node (node (lf 1204357) (lf 1130494775062216712) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 7969786150348663422988) (lf 16040452263) (lf 16040452263)) (lf 1810525) (lf 3440987)) (node (node (lf 11879456905) (lf 16443179040) (lf 11879456905) (lf 11879456905)) (node (lf 12953542831) (lf 747680008495218710) (lf 12953542831) (lf 12953542831)) (lf 1099004218327990436) (lf 139648446742556)) (node (node (lf 981886983952629915) (lf 1130534362850115672) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 126457260597442) (lf 8191327236412815376420) (lf 126457260597442) (lf 126457260597442)) (lf 2007219) (lf 1523770)) (node (node (lf 6912663591) (lf 7969741112153366380552) (lf 6912663591) (lf 6912663591)) (lf 1744981) (lf 210015244697694) (lf 119859653066816))) (node (node (node (lf 10000343173) (lf 1130485979237498892) (lf 10000343173) (lf 10000343173)) (node (lf 12550856883) (lf 7305604288900155785236) (lf 12550856883) (lf 12550856883)) (lf 6510338139) (lf 3457383)) (node (node (lf 1220629) (lf 134701181108260) (lf 1220629) (lf 1220629)) (node (lf 1144019870952112302) (lf 891797393312579610) (lf 1144019870952112302) (lf 1144019870952112302)) (lf 1108016365720846502) (lf 126454307012636)) (node (node (lf 990878240020267148) (lf 6493920521460625080328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 110514274869385) (lf 8191327237512327004198) (lf 110514274869385) (lf 110514274869385)) (lf 2007269) (lf 126457259802696)) (node (node (lf 7046832165) (lf 891813890416492552) (lf 7046832165) (lf 7046832165)) (lf 9003002018649834291348) (lf 3195149) (lf 8486484168583169130568))) (node (node (node (lf 13422952585) (lf 134702523645972) (lf 13422952585) (lf 13422952585)) (node (lf 101717107859607) (lf 6494001592850987663380) (lf 101717107859607) (lf 101717107859607)) (lf 1144037465621381278) (lf 3219847)) (node (node (lf 12215050386) (lf 1103512761730449446) (lf 12215050386) (lf 12215050386)) (node (lf 5033746499) (lf 972874282441244704) (lf 5033746499) (lf 5033746499)) (lf 7315480619) (lf 125355869110316)) (node (node (lf 14966579351) (lf 7453160220494521352200) (lf 14966579351) (lf 14966579351)) (node (lf 1695823) (lf 1071953475720249392) (lf 1695823) (lf 1695823)) (lf 17114783975) (lf 123159932829786)) (node (node (lf 26941055131661) (lf 8191327221019652587528) (lf 26941055131661) (lf 26941055131661)) (lf 729161) (lf 3227941) (lf 136354475212896))) (node (node (node (lf 1433745) (lf 1130522263792844822) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 7969687076654419230742) (lf 1531963) (lf 1531963)) (lf 843875) (lf 94568469331996)) (node (node (lf 1261056276323008520) (lf 138001998348358) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 125908377215173) (lf 7969741127546529169444) (lf 125908377215173) (lf 125908377215173)) (lf 16040911055) (lf 136350985551916)) (node (node (lf 15235080355) (lf 891787497707929608) (lf 15235080355) (lf 15235080355)) (node (lf 1695945) (lf 909834883848290372) (lf 1695945) (lf 1695945)) (lf 2056379) (lf 126456051843126)) (node (node (lf 8707709976289488486540) (lf 666609717644263436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 136354006204616) (lf 3506497) (lf 9371981937213971415130)))) (node (node (node (node (lf 1597587) (lf 138001058430984) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 101164465848332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510321749) (lf 3318163)) (node (node (lf 1812111379) (lf 16845176864) (lf 1812111379) (lf 1812111379)) (node (lf 12953510047) (lf 792716004769005590) (lf 12953510047) (lf 12953510047)) (lf 61029942616135) (lf 8412580074508629049372)) (node (node (lf 18143888236565) (lf 138004682096744) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964805) (lf 7305703377987562766374) (lf 48933166964805) (lf 48933166964805)) (lf 2023603) (lf 109964048269376)) (node (node (lf 100067236438178) (lf 6494019600652427411464) (lf 100067236438178) (lf 100067236438178)) (lf 119311307530437) (lf 17114718431) (lf 9150593972437638709312))) (node (node (node (lf 11074117765) (lf 1130494775330652172) (lf 11074117765) (lf 11074117765)) (node (lf 12550824083) (lf 738671705165398036) (lf 12550824083) (lf 12550824083)) (lf 105785658228184424664121374) (lf 3457387)) (node (node (lf 117108525670533) (lf 1103475378334548006) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144016572148727966) (lf 101165405372442) (lf 1144016572148727966) (lf 1144016572148727966)) (lf 9076870067985174806694) (lf 8412724189696705167388)) (node (node (lf 990895282651824268) (lf 7453151213295266594824) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14564270277) (lf 8781650069469870669862) (lf 14564270277) (lf 14564270277)) (lf 8121147495) (lf 1785946)) (node (node (lf 1333122667527847944) (lf 7305793433487435923464) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 6375923735) (lf 3260687) (lf 8486529204579442917448))) (node (node (node (lf 1206980094371930116) (lf 137998642249748) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 100617327796375) (lf 7969759133148945661972) (lf 100617327796375) (lf 100617327796375)) (lf 53332690051105) (lf 3441021)) (node (node (lf 1543675913) (lf 1130512369530224682) (lf 1543675913) (lf 1543675913)) (node (lf 15235326147) (lf 122058139484192) (lf 15235326147) (lf 15235326147)) (lf 1630362445313294378) (lf 100067101294636)) (node (node (lf 53330676293661) (lf 8781325793804024987656) (lf 53330676293661) (lf 53330676293661)) (node (lf 6375989319) (lf 999907981276201030) (lf 6375989319) (lf 6375989319)) (lf 2039929) (lf 139652607492186)) (node (node (lf 97318390292621) (lf 1071931485487693832) (lf 97318390292621) (lf 97318390292621)) (lf 6510288981) (lf 3162411) (lf 139653412798566))) (node (node (node (lf 1695919) (lf 137999044313114) (lf 1695919) (lf 1695919)) (node (lf 12550824107) (lf 972859988789952534) (lf 12550824107) (lf 12550824107)) (lf 15504007363) (lf 9371720694350722990108)) (node (node (lf 87421711769747) (lf 16443179112) (lf 87421711769747) (lf 87421711769747)) (node (lf 1026937276696404162) (lf 7969759141945038684196) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1144045712428351662) (lf 9371927868729675431980)) (node (node (lf 1351717) (lf 6125057697579801018376) (lf 1351717) (lf 1351717)) (node (lf 1843345) (lf 909835983359918150) (lf 1843345) (lf 1843345)) (lf 2056413) (lf 8486511180285328752694)) (node (node (lf 3288719399) (lf 7231817308207136849932) (lf 3288719399) (lf 3288719399)) (lf 52233044189259) (lf 3293511) (lf 9371972933313251541088)))) (node (node (node (node (lf 872488965) (lf 1130514566271811592) (lf 872488965) (lf 872488965)) (node (lf 106114751766673) (lf 828744804740546580) (lf 106114751766673) (lf 106114751766673)) (lf 15101305051) (lf 3490145)) (node (node (lf 12013707411) (lf 1130494776941264932) (lf 12013707411) (lf 12013707411)) (node (lf 12550856879) (lf 882787997316579350) (lf 12550856879) (lf 12550856879)) (lf 108203214782563847118798886) (lf 109961632350236)) (node (node (lf 18143888187405) (lf 6051162634893771505672) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964745) (lf 891813892429758502) (lf 48933166964745) (lf 48933166964745)) (lf 1859795) (lf 125357211287616)) (node (node (lf 1035927981531652258) (lf 765686710423339016) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 121510599237829) (lf 3195139) (lf 123158724870216))) (node (node (node (lf 13221798021) (lf 134699570495500) (lf 13221798021) (lf 13221798021)) (node (lf 1396180759362289686) (lf 891794094777696276) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 140202833862863) (lf 3375481)) (node (node (lf 116558232961156) (lf 1103490771497566246) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926222913568) (lf 972867685371379744) (lf 175926222913568) (lf 175926222913568)) (lf 66527500755017) (lf 9371972895929856196636)) (node (node (lf 6375612447) (lf 5682272789415183171592) (lf 6375612447) (lf 6375612447)) (node (lf 972888033719779464) (lf 101166479114282) (lf 972888033719779464) (lf 972888033719779464)) (lf 1040503) (lf 2031736)) (node (node (lf 102816082665643) (lf 882780300735184904) (lf 102816082665643) (lf 102816082665643)) (lf 1777753) (lf 3424537) (lf 125358553464916))) (node (node (node (lf 774704907479523460) (lf 1103472078725873686) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 9076626847213796245654) (lf 972878684514615316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401323098144) (lf 3359103)) (node (node (lf 5972877321) (lf 1130534359763107882) (lf 5972877321) (lf 5972877321)) (node (lf 14161633475) (lf 999907975236206624) (lf 14161633475) (lf 14161633475)) (lf 7315693613) (lf 105564659515436)) (node (node (lf 2885984291) (lf 7305604282303086018568) (lf 2885984291) (lf 2885984291)) (node (lf 1827023) (lf 111063023288394) (lf 1827023) (lf 1827023)) (lf 1693419988130267224) (lf 139653010145376)) (node (node (lf 103915728511141) (lf 6124985642184786214924) (lf 103915728511141) (lf 103915728511141)) (lf 8120901705) (lf 3359031) (lf 9150593983432754987092))) (node (node (node (lf 2214731789) (lf 1130525562596212762) (lf 2214731789) (lf 2214731789)) (node (lf 12953559227) (lf 828752501456273430) (lf 12953559227) (lf 12953559227)) (lf 107598678076773038304280644) (lf 109961632350236)) (node (node (lf 120407060603027) (lf 1103500669115629636) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026937276696404100) (lf 792723701350400036) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1941681) (lf 1490998)) (node (node (lf 125905692565667) (lf 7305649318299359805448) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107603027) (lf 8781650087062056714310) (lf 6107603027) (lf 6107603027)) (lf 2007229) (lf 9371981917422762115126)) (node (node (lf 11879702699) (lf 882782497342226444) (lf 11879702699) (lf 11879702699)) (lf 121510733439179) (lf 3424597) (lf 1130480481410842632)))) (node (node (node (node (lf 4630618117) (lf 134699302060040) (lf 4630618117) (lf 4630618117)) (node (lf 864788446912544912) (lf 675621314945531924) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101304989) (lf 3424613)) (node (node (lf 14161207443) (lf 134702523777060) (lf 14161207443) (lf 14161207443)) (node (lf 17114292383) (lf 8781650060673777647638) (lf 17114292383) (lf 17114292383)) (lf 135805726941351) (lf 116558702215196)) (node (node (lf 121506572230797) (lf 5534689829625983565832) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 7305793449980110340134) (lf 57729259970569) (lf 57729259970569)) (lf 991349) (lf 1638472)) (node (node (lf 3288653833) (lf 7969786148149640167432) (lf 3288653833) (lf 3288653833)) (lf 9003002018649834406084) (lf 3514795) (lf 8412670170690432434248))) (node (node (node (lf 9664798852) (lf 137998641659924) (lf 9664798852) (lf 9664798852)) (node (lf 101717107957911) (lf 828752501322055700) (lf 101717107957911) (lf 101717107957911)) (lf 1144037465621479630) (lf 3473785)) (node (node (lf 450583) (lf 1130522264866586662) (lf 450583) (lf 450583)) (node (lf 106115557171377) (lf 101166210138144) (lf 106115557171377) (lf 106115557171377)) (lf 8121032805) (lf 1409068)) (node (node (lf 10671579287) (lf 6272568599774962565128) (lf 10671579287) (lf 10671579287)) (node (lf 13826089154) (lf 972878686393663536) (lf 13826089154) (lf 13826089154)) (lf 974903) (lf 125358553464916)) (node (node (lf 102266125508770) (lf 8191246156226359771144) (lf 102266125508770) (lf 102266125508770)) (lf 6510288969) (lf 3178785) (lf 123159932829786))) (node (node (node (lf 94568470126724) (lf 1130500273559961622) (lf 94568470126724) (lf 94568470126724)) (node (lf 136352328261814) (lf 8191327227616722354196) (lf 136352328261814) (lf 136352328261814)) (lf 123709958095064) (lf 3506559)) (node (node (lf 5972959241) (lf 1103500667773452336) (lf 5972959241) (lf 5972959241)) (node (lf 11953868501719538221060) (lf 122052770775072) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1957999) (lf 119858310889516)) (node (node (lf 12013838499) (lf 747672307484590088) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 122058139566174) (lf 16040714443) (lf 16040714443)) (lf 1121531563521802424) (lf 136354877866086)) (node (node (lf 130303739076749) (lf 7231790286609372577804) (lf 130303739076749) (lf 130303739076749)) (lf 136904298930377) (lf 3350935) (lf 8486511200076538052698))) (node (node (node (lf 3288604689) (lf 137999849668640) (lf 3288604689) (lf 3288604689)) (node (lf 12953559197) (lf 6272640665065582018582) (lf 12953559197) (lf 12953559197)) (lf 125909316706469) (lf 123155772080156)) (node (node (lf 120409073901723) (lf 1130534361642156102) (lf 120409073901723) (lf 120409073901723)) (node (lf 127007083520195) (lf 101166076461092) (lf 127007083520195) (lf 127007083520195)) (lf 2023669) (lf 136351656640566)) (node (node (lf 1026915284114751620) (lf 6494001586253917896712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 1071978764487688286) (lf 14295916691) (lf 14295916691)) (lf 1126034063100707004) (lf 126456320278586)) (node (node (lf 11745452199) (lf 738667311682322444) (lf 11745452199) (lf 11745452199)) (lf 9224371956933029675162) (lf 3424599) (lf 74774642688008))))) (node (node (node (node (node (lf 1335429) (lf 1130496974085505032) (lf 1335429) (lf 1335429)) (node (lf 1958063) (lf 792710507210866700) (lf 1958063) (lf 1958063)) (lf 6510321755) (lf 3490139)) (node (node (lf 1187977) (lf 16845832224) (lf 1187977) (lf 1187977)) (node (lf 12953542815) (lf 7969759134248457289750) (lf 12953542815) (lf 12953542815)) (lf 9003074083391570215076) (lf 8043618171436002656284)) (node (node (lf 981886983818403986) (lf 134705073422430) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 126457663258823) (lf 972867686445547556) (lf 126457663258823) (lf 126457663258823)) (lf 2056439) (lf 119859250413626)) (node (node (lf 10847144912193109418018) (lf 8191102041038283653128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 102762974726248130400632900) (lf 140204310388959) (lf 123158187999296))) (node (node (node (lf 11074084997) (lf 1130488178260787212) (lf 11074084997) (lf 11074084997)) (node (lf 12282388643) (lf 7969687075554907602964) (lf 12282388643) (lf 12282388643)) (lf 69825498701915) (lf 3359083)) (node (node (lf 5704491029) (lf 137999715991588) (lf 5704491029) (lf 5704491029)) (node (lf 1144019870952112286) (lf 891813891624452122) (lf 1144019870952112286) (lf 1144019870952112286)) (lf 1071983720075411622) (lf 136349911810076)) (node (node (lf 990895282651873428) (lf 828743704423596040) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14564270279) (lf 972868785957175334) (lf 14564270279) (lf 14564270279)) (lf 2007253) (lf 136352864600136)) (node (node (lf 7046733833) (lf 972878683709308936) (lf 7046733833) (lf 7046733833)) (lf 6376071239) (lf 3260685) (lf 9371927884122838220872))) (node (node (node (lf 109960827576452) (lf 138001058529300) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802102669479) (lf 828753600833699860) (lf 135802102669479) (lf 135802102669479)) (lf 1144036915530023070) (lf 3375485)) (node (node (lf 12215107735) (lf 1130534359494672422) (lf 12215107735) (lf 12215107735)) (node (lf 13356277955) (lf 96764002959392) (lf 13356277955) (lf 13356277955)) (lf 7449698347) (lf 126455380754476)) (node (node (lf 1826975) (lf 7969669054559328321544) (lf 1826975) (lf 1826975)) (node (lf 5302214727) (lf 972885284000301124) (lf 5302214727) (lf 5302214727)) (lf 17114783927) (lf 125358956118106)) (node (node (lf 24741897609229) (lf 972852293282758664) (lf 24741897609229) (lf 24741897609229)) (lf 991321) (lf 3227943) (lf 126459138850916))) (node (node (node (lf 1695889) (lf 1130525562327777302) (lf 1695889) (lf 1695889)) (node (lf 172627285393450) (lf 738672804677025814) (lf 172627285393450) (lf 172627285393450)) (lf 15504023779) (lf 8043555121041219354652)) (node (node (lf 1269787) (lf 134704671424600) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 747687705076613156) (lf 117111478853765) (lf 117111478853765)) (lf 16040911023) (lf 139649520484396)) (node (node (lf 12013887651) (lf 972852292208558088) (lf 12013887651) (lf 12013887651)) (node (lf 1843407) (lf 972885278631592004) (lf 1843407) (lf 1843407)) (lf 893021) (lf 8486457137089800208438)) (node (node (lf 8707709974640019669132) (lf 8781316788803793485836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 136354476007624) (lf 3522881) (lf 9372063002007264231514)))) (node (node (node (node (lf 1597603) (lf 1103489669972656136) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 675621310113693716) (lf 106114751783085) (lf 106114751783085)) (lf 6510321693) (lf 3375457)) (node (node (lf 1812127763) (lf 134706147213344) (lf 1812127763) (lf 1812127763)) (node (lf 17114341559) (lf 972878684648833046) (lf 17114341559) (lf 17114341559)) (lf 61029942616103) (lf 8486367050803601473564)) (node (node (lf 18143888236557) (lf 5460866824533992112136) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259987013) (lf 7969786164642314584102) (lf 57729259987013) (lf 57729259987013)) (lf 2056419) (lf 1572928)) (node (node (lf 126455515504802) (lf 828755799051681800) (lf 126455515504802) (lf 126455515504802)) (lf 119311307530389) (lf 1148555360443678942) (lf 9371954901322555981888))) (node (node (node (lf 13221601413) (lf 1130496974353940492) (lf 13221601413) (lf 13221601413)) (node (lf 837769598262853778) (lf 747678904554356756) (lf 837769598262853778) (lf 837769598262853778)) (lf 123710025195727) (lf 3285391)) (node (node (lf 85771907383428) (lf 1130496976098770982) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 747687700647411744) (lf 1581121) (lf 1581121)) (lf 66527500755045) (lf 8486511165991677591580)) (node (node (lf 1302559) (lf 7969660047360073564168) (lf 1302559) (lf 1302559)) (node (lf 13490495625) (lf 1071947978162110502) (lf 13490495625) (lf 13490495625)) (lf 991351) (lf 1835104)) (node (node (lf 1400875) (lf 7453367386077380771848) (lf 1400875) (lf 1400875)) (lf 12618104422856315781190) (lf 3293455) (lf 9150620998433449492552))) (node (node (node (lf 1206988890464952324) (lf 1130534358286712852) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12282290327) (lf 7969786154746709934100) (lf 12282290327) (lf 12282290327)) (lf 1585320401457348696) (lf 3473789)) (node (node (lf 5972877333) (lf 1130514568553513002) (lf 5972877333) (lf 5972877333)) (node (lf 13624729795) (lf 12348882976) (lf 13624729795) (lf 13624729795)) (lf 1941613) (lf 7379535393577343860780)) (node (node (lf 6509830161) (lf 693629111553441800) (lf 6509830161) (lf 6509830161)) (node (lf 7449731143) (lf 108864000032838) (lf 7449731143) (lf 7449731143)) (lf 13872496543863466164312) (lf 125359358771296)) (node (node (lf 130304007577771) (lf 5534689831825006821388) (lf 130304007577771) (lf 130304007577771)) (lf 8120901717) (lf 3211569) (lf 9150566961834990714964))) (node (node (node (lf 113261375897744) (lf 1130496975293464602) (lf 113261375897744) (lf 113261375897744)) (node (lf 12550824091) (lf 82470351667222) (lf 12550824091) (lf 12550824091)) (lf 15504007331) (lf 100066027552796)) (node (node (lf 102815008792731) (lf 16845832296) (lf 102815008792731) (lf 102815008792731)) (node (lf 954873085387358340) (lf 828759099465662500) (lf 954873085387358340) (lf 954873085387358340)) (lf 1958125) (lf 8412724198492798189612)) (node (node (lf 55528357404707) (lf 6493992579054663139336) (lf 55528357404707) (lf 55528357404707)) (node (lf 123159128375440) (lf 8191327255104513048646) (lf 123159128375440) (lf 123159128375440)) (lf 2056381) (lf 9150593966940080570422)) (node (node (lf 3154468903) (lf 7305604284502109274124) (lf 3154468903) (lf 3154468903)) (lf 52232909840411) (lf 3342663) (lf 9150621011627589025888)))) (node (node (node (node (lf 4630585349) (lf 1103500665089097736) (lf 4630585349) (lf 4630585349)) (node (lf 12953460909) (lf 7305586274501646270484) (lf 12953460909) (lf 12953460909)) (lf 14832853205) (lf 3514795)) (node (node (lf 14161191059) (lf 1103475378200330276) (lf 14161191059) (lf 14161191059)) (node (lf 12550856863) (lf 8191246163922941165590) (lf 12550856863) (lf 12550856863)) (lf 108203214755541699262988326) (lf 8043681221830785957916)) (node (node (lf 51129505521685) (lf 6124949611188743929864) (lf 51129505521685) (lf 51129505521685)) (node (lf 57729259986953) (lf 972878685722574886) (lf 57729259986953) (lf 57729259986953)) (lf 1859763) (lf 126456722931776)) (node (node (lf 3288653861) (lf 828759097586614280) (lf 3288653861) (lf 3288653861)) (lf 121510599237781) (lf 3318163) (lf 126457259802696))) (node (node (node (lf 7231862348606289805445) (lf 1130534357749841932) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11437512780695877238806) (lf 972858889278324756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 140202833862815) (lf 3408249)) (node (node (lf 954848892909928580) (lf 1130512369261789222) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559225) (lf 999889283538255904) (lf 12953559225) (lf 12953559225)) (lf 8121032807) (lf 100067101294636)) (node (node (lf 2080595991) (lf 675614713043927048) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 882798992432857130) (lf 1663051) (lf 1663051)) (lf 8523800631) (lf 2080894)) (node (node (lf 102815948431523) (lf 8781532959386884407304) (lf 102815948431523) (lf 102815948431523)) (lf 6510288981) (lf 3490073) (lf 126458065109076))) (node (node (node (lf 85771571798148) (lf 1130493676490096662) (lf 85771571798148) (lf 85771571798148)) (node (lf 136902151184567) (lf 999900282278887444) (lf 136902151184567) (lf 136902151184567)) (lf 15101321437) (lf 3383707)) (node (node (lf 2214764553) (lf 138001058758704) (lf 2214764553) (lf 2214764553)) (node (lf 15235375299) (lf 108858631045152) (lf 15235375299) (lf 15235375299)) (lf 1941733) (lf 109962706092076)) (node (node (lf 2886000675) (lf 7969687068957837836296) (lf 2886000675) (lf 2886000675)) (node (lf 1958095) (lf 999917876880851032) (lf 1958095) (lf 1958095)) (lf 136905775325369) (lf 126459138850916)) (node (node (lf 97318390243469) (lf 6272559594774731063308) (lf 97318390243469) (lf 97318390243469)) (lf 123709622493385) (lf 3522871) (lf 9150611997831264501844))) (node (node (node (lf 3288473613) (lf 1130534358689366042) (lf 3288473613) (lf 3288473613)) (node (lf 12685107373) (lf 7231862349700968775702) (lf 12685107373) (lf 12685107373)) (lf 107598678076773038304280612) (lf 1277980)) (node (node (lf 120409073885339) (lf 134703328591940) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 8781442902787499622436) (lf 1630279) (lf 1630279)) (lf 15973843120) (lf 116560447045686)) (node (node (lf 125905692565637) (lf 7969732104954111623176) (lf 125905692565637) (lf 125905692565637)) (node (lf 745555) (lf 1071965570348154950) (lf 745555) (lf 745555)) (lf 1941725) (lf 8486403096093294919738)) (node (node (lf 11879702695) (lf 891789696731185164) (lf 11879702695) (lf 11879702695)) (lf 121510733373595) (lf 3490133) (lf 1130484879457419272)))) (node (node (node (node (lf 4630683653) (lf 137997836943368) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 6051225691885624573972) (lf 1466419) (lf 1466419)) (lf 14832803997) (lf 3457381)) (node (node (lf 12013756563) (lf 1103492970386636836) (lf 12013756563) (lf 12013756563)) (node (lf 17114259631) (lf 738675003700281370) (lf 17114259631) (lf 17114259631)) (lf 131407143297191) (lf 119857237147676)) (node (node (lf 103914386137229) (lf 5682263782215928414216) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745161) (lf 7969885243834116915238) (lf 57730333745161) (lf 57730333745161)) (lf 958565) (lf 116561655005256)) (node (node (lf 7046832167) (lf 8191147077034557440008) (lf 7046832167) (lf 7046832167)) (lf 9003002018649834406036) (lf 3547567) (lf 8486457146985404858440))) (node (node (node (lf 109960827576452) (lf 1103472078591655956) (lf 109960827576452) (lf 109960827576452)) (node (lf 12416639143) (lf 7969732111551181389844) (lf 12416639143) (lf 12416639143)) (lf 1008928926708908190) (lf 3506553)) (node (node (lf 100615985488019) (lf 1130525563401519142) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115490054320) (lf 972868784883023904) (lf 106115490054320) (lf 106115490054320)) (lf 7047258185) (lf 116559775957036)) (node (node (lf 1302683) (lf 6493929528659879837704) (lf 1302683) (lf 1302683)) (node (lf 14631420107) (lf 101166881767472) (lf 14631420107) (lf 14631420107)) (lf 17114800375) (lf 126458065109076)) (node (node (lf 102266259726498) (lf 891787499989942280) (lf 102266259726498) (lf 102266259726498)) (lf 8120967257) (lf 3211553) (lf 136354072559706))) (node (node (node (lf 385055) (lf 134702523662358) (lf 385055) (lf 385055)) (node (lf 16644513974) (lf 972858890352525332) (lf 16644513974) (lf 16644513974)) (lf 1859683) (lf 3539327)) (node (node (lf 1261056276323024916) (lf 1130525564072607792) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 117111478853827) (lf 6494001601647080685604) (lf 117111478853827) (lf 117111478853827)) (lf 8523735143) (lf 123156845821996)) (node (node (lf 15235063971) (lf 792708304429383688) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 130854232637544) (lf 14966972615) (lf 14966972615)) (lf 136905573990584) (lf 139653412798566)) (node (node (lf 6936768500368374268044) (lf 7305577262904345001996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1117015867454554312) (lf 3375425) (lf 9150593986731289870426))) (node (node (node (lf 9731940489) (lf 134701583253536) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 6494001593950499291158) (lf 12684992669) (lf 12684992669)) (lf 130307497435301) (lf 125354795368476)) (node (node (lf 120409073868947) (lf 134703731245130) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007486189767) (lf 1071957877390688292) (lf 127007486189767) (lf 127007486189767)) (lf 2056437) (lf 139650191573046)) (node (node (lf 125355399856260) (lf 828753600028393480) (lf 125355399856260) (lf 125355399856260)) (lf 14698569923) (lf 2089087) (lf 8265042170506912530496)) (node (node (lf 1433771) (lf 6494001588452941152268) (lf 1433771) (lf 1433771)) (lf 9224371956933029609626) (lf 3490135) (lf 137997836353544))))) (node (node (node (node (node (lf 1597573) (lf 1130500272620437512) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 972878683977744396) (lf 1450033) (lf 1450033)) (lf 6241869909) (lf 3178845)) (node (node (lf 1450129) (lf 134703730999328) (lf 1450129) (lf 1450129)) (node (lf 17114341563) (lf 7305703369191469744150) (lf 17114341563) (lf 17114341563)) (lf 1099008066820014244) (lf 7379562406379015110684)) (node (node (lf 981886983952621714) (lf 1130534363252768862) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 126457663250626) (lf 1071946878650482724) (lf 126457663250626) (lf 126457663250626)) (lf 2023651) (lf 125356808634426)) (node (node (lf 127005875298467) (lf 747672311913824264) (lf 127005875298467) (lf 127005875298467)) (lf 102762974726248130400632852) (lf 17114783983) (lf 139650862661696))) (node (node (node (lf 13221568645) (lf 134699569905676) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 8191048004439824875540) (lf 12282388627) (lf 12282388627)) (lf 8523620447) (lf 3391851)) (node (node (lf 10182981046450943836164) (lf 1103512761596231716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1144019870952046750) (lf 972878684917268506) (lf 1144019870952046750) (lf 1144019870952046750)) (lf 1108012517094375590) (lf 139648446742556)) (node (node (lf 990895282651873420) (lf 7231790284410349322248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13490512009) (lf 8781623047872106397734) (lf 13490512009) (lf 13490512009)) (lf 2023543) (lf 139651399532616)) (node (node (lf 7046832137) (lf 999900281473581064) (lf 7046832137) (lf 7046832137)) (lf 6376071191) (lf 3293453) (lf 8486511190180933402696))) (node (node (node (lf 1155085) (lf 1103500665894404116) (lf 1155085) (lf 1155085)) (node (lf 12282388647) (lf 8191102047635353419796) (lf 12282388647) (lf 12282388647)) (lf 1843297) (lf 3391869)) (node (node (lf 100066162565266) (lf 1130500274902138922) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624713411) (lf 108863999754272) (lf 13624713411) (lf 13624713411)) (lf 1630363545496207434) (lf 136350985551916)) (node (node (lf 4362346525) (lf 8191029983444245594120) (lf 4362346525) (lf 4362346525)) (node (lf 6375989323) (lf 107764488405060) (lf 6375989323) (lf 6375989323)) (lf 16577781943) (lf 126458467762266)) (node (node (lf 26941055082509) (lf 999873891047030792) (lf 26941055082509) (lf 26941055082509)) (lf 53332287332425) (lf 3309863) (lf 139653278580836))) (node (node (node (lf 1433759) (lf 137998776467478) (lf 1433759) (lf 1433759)) (node (lf 172627285393434) (lf 101165136347158) (lf 172627285393434) (lf 172627285393434)) (lf 15369789635) (lf 8264916049926136627228)) (node (node (lf 50031738724379) (lf 138003206307928) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571875973) (lf 8781397866791225835556) (lf 125907571875973) (lf 125907571875973)) (lf 17114718415) (lf 8265096202707324796972)) (node (node (lf 15235113123) (lf 999873890375434248) (lf 15235113123) (lf 15235113123)) (node (lf 1843401) (lf 999906876395864132) (lf 1843401) (lf 1843401)) (lf 208914994790492) (lf 9150539923744552026166)) (node (node (lf 8707709976289488437388) (lf 6051225687487578062860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1117015867454554312) (lf 3547567) (lf 8486529217773582450784)))) (node (node (node (node (lf 106663500726404) (lf 1130511267736879112) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702701) (lf 6124994653782087483412) (lf 11879702701) (lf 11879702701)) (lf 6241820701) (lf 3408225)) (node (node (lf 10134659219) (lf 138004682096672) (lf 10134659219) (lf 10134659219)) (node (lf 17114341551) (lf 999900282413105174) (lf 17114341551) (lf 17114341551)) (lf 57731273252903) (lf 9150449837458353291292)) (node (node (lf 51129505521691) (lf 5682227753418909384712) (lf 51129505521691) (lf 51129505521691)) (node (lf 40136939708425) (lf 8191147093527231856678) (lf 40136939708425) (lf 40136939708425)) (lf 2056403) (lf 116561118134336)) (node (node (lf 126456052375714) (lf 7231889363602151653384) (lf 126456052375714) (lf 126456052375714)) (lf 121510330785989) (lf 3162371) (lf 116561655005256))) (node (node (node (lf 11074183301) (lf 1130500272888872972) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 101165002129428) (lf 1499191) (lf 1499191)) (lf 140202833862875) (lf 3482023)) (node (node (lf 954848892909928580) (lf 1130500274633703462) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475369008) (lf 882795691481792544) (lf 21475369008) (lf 21475369008)) (lf 57731273498697) (lf 9150593952646429409308)) (node (node (lf 2214846491) (lf 8191020976244990836744) (lf 2214846491) (lf 2214846491)) (node (lf 119310502109321) (lf 7969786166841337839658) (lf 119310502109321) (lf 119310502109321)) (lf 8121147447) (lf 1867876)) (node (node (lf 3959791659) (lf 7969876220142187741192) (lf 3959791659) (lf 3959791659)) (lf 12618104422856315781142) (lf 3326223) (lf 119860995244116))) (node (node (node (lf 95118293082253) (lf 1130488178931875862) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577388711) (lf 792714905257377812) (lf 16577388711) (lf 16577388711)) (lf 12986944728738600517664) (lf 3506557)) (node (node (lf 2214780937) (lf 1130525563669954602) (lf 2214780937) (lf 2214780937)) (node (lf 14161600707) (lf 891820483057057824) (lf 14161600707) (lf 14161600707)) (lf 893029) (lf 102266124582956)) (node (node (lf 6510092321) (lf 828747002958528520) (lf 6510092321) (lf 6510092321)) (node (lf 1695947) (lf 1071965575314260038) (lf 1695947) (lf 1695947)) (lf 1693419988264583272) (lf 126458870415456)) (node (node (lf 95119232770189) (lf 666609712812425228) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769417) (lf 3244337) (lf 8412724220483030745172))) (node (node (node (lf 1187857) (lf 1130500273828397082) (lf 1187857) (lf 1187857)) (node (lf 12550758555) (lf 6125057705276382412822) (lf 12550758555) (lf 12550758555)) (lf 1035953273856082082) (lf 102265050841116)) (node (node (lf 120407194837147) (lf 138004682702958) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026930679425286276) (lf 7305703376888051138596) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040960177) (lf 9371954890327439704108)) (node (node (lf 6778363941) (lf 828752500516749320) (lf 6778363941) (lf 6778363941)) (node (lf 1728595) (lf 972886378143219782) (lf 1728595) (lf 1728595)) (lf 2007277) (lf 8486529194683838267446)) (node (node (lf 7449468971) (lf 738667307118886924) (lf 7449468971) (lf 7449468971)) (lf 12765570287955625000986) (lf 3195211) (lf 9371981940512506298464)))) (node (node (node (node (lf 1409392645) (lf 1130522262853320712) (lf 1409392645) (lf 1409392645)) (node (lf 11879686289) (lf 7969669061156398088212) (lf 11879686289) (lf 11879686289)) (lf 14832853149) (lf 3375461)) (node (node (lf 10403111059) (lf 1130496975964553252) (lf 10403111059) (lf 10403111059)) (node (lf 17114292407) (lf 8191327228716233981974) (lf 17114292407) (lf 17114292407)) (lf 131407143526567) (lf 8265042150715703230492)) (node (node (lf 86322065875085) (lf 6493884492663606050824) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745221) (lf 101166210678822) (lf 57730333745221) (lf 57730333745221)) (lf 1728691) (lf 136352327729216)) (node (node (lf 2617548809) (lf 7231916385199915925512) (lf 2617548809) (lf 2617548809)) (lf 119311307415701) (lf 3350935) (lf 136352864600136))) (node (node (node (lf 1122313) (lf 1103464382010146836) (lf 1122313) (lf 1122313)) (node (lf 12416639155) (lf 81370840039444) (lf 12416639155) (lf 12416639155)) (lf 140202699612367) (lf 3424633)) (node (node (lf 116558702747780) (lf 1103492970520854566) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953559217) (lf 90166933094432) (lf 12953559217) (lf 12953559217)) (lf 7047274569) (lf 102266124582956)) (node (node (lf 6375596059) (lf 6051207670890045292552) (lf 6375596059) (lf 6375596059)) (node (lf 1486237360290619458) (lf 891806191687614506) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 974951) (lf 119860995244116)) (node (node (lf 95669055742114) (lf 7453376393276635529224) (lf 95669055742114) (lf 95669055742114)) (lf 8120901717) (lf 3162395) (lf 136353669906516))) (node (node (node (lf 94567664820356) (lf 1130494776001740822) (lf 94567664820356) (lf 94567664820356)) (node (lf 12886417590) (lf 7305793440084505690132) (lf 12886417590) (lf 12886417590)) (lf 15101321433) (lf 3408255)) (node (node (lf 5972959253) (lf 1130512369932877872) (lf 5972959253) (lf 5972959253)) (node (lf 1613893) (lf 999917870841004064) (lf 1613893) (lf 1613893)) (lf 1941677) (lf 7822320301741961707564)) (node (node (lf 11208532131) (lf 8191047997842755108872) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 118759604682840) (lf 13893198023) (lf 13893198023)) (lf 136905708437720) (lf 136354743648356)) (node (node (lf 130304007577741) (lf 6493920523659648335884) (lf 130304007577741) (lf 130304007577741)) (lf 136904298930389) (lf 3359035) (lf 9371981933915436531796))) (node (node (node (lf 2214731785) (lf 134701180551200) (lf 2214731785) (lf 2214731785)) (node (lf 12685107357) (lf 7969732112650693017622) (lf 12685107357) (lf 12685107357)) (lf 107598678076771388835266596) (lf 116558702215196)) (node (node (lf 102815008776339) (lf 134703462809670) (lf 102815008776339) (lf 102815008776339)) (node (lf 6912811079) (lf 909828290805055524) (lf 6912811079) (lf 6912811079)) (lf 974965) (lf 119858981978166)) (node (node (lf 94569074278532) (lf 738665112659066888) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698586323) (lf 999910174930747466) (lf 14698586323) (lf 14698586323)) (lf 1941693) (lf 116560715481146)) (node (node (lf 1450159) (lf 6125057699778824273932) (lf 1450159) (lf 1450159)) (lf 122610245066907) (lf 3359063) (lf 1130485978969063432)))) (node (node (node (node (lf 4630814725) (lf 1130534357481406472) (lf 4630814725) (lf 4630814725)) (node (lf 3959873587) (lf 6125012668180596998164) (lf 3959873587) (lf 3959873587)) (lf 1008927827197329564) (lf 3506533)) (node (node (lf 14161240211) (lf 1130514568150859812) (lf 14161240211) (lf 14161240211)) (node (lf 17114259615) (lf 747682203089240090) (lf 17114259615) (lf 17114259615)) (lf 135805189808295) (lf 123155772080156)) (node (node (lf 121506572181645) (lf 666607513789169672) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512069) (lf 8191246172719034187814) (lf 13490512069) (lf 13490512069)) (lf 958549) (lf 123158724870216)) (node (node (lf 7046750217) (lf 792708308187611144) (lf 7046750217) (lf 7046750217)) (lf 9002984002601856041108) (lf 3383707) (lf 9150539933640156676168))) (node (node (node (lf 109960827576452) (lf 1130493676355878932) (lf 109960827576452) (lf 109960827576452)) (node (lf 12416639127) (lf 8191093040436098662420) (lf 12416639127) (lf 12416639127)) (lf 1144037465621479582) (lf 3539321)) (node (node (lf 100066162565266) (lf 134701315325990) (lf 100066162565266) (lf 100066162565266)) (node (lf 4765294659) (lf 999890383049900064) (lf 4765294659) (lf 4765294659)) (lf 8121032777) (lf 119858310889516)) (node (node (lf 14966579355) (lf 828744803935240200) (lf 14966579355) (lf 14966579355)) (node (lf 14631395522) (lf 891809490222497840) (lf 14631395522) (lf 14631395522)) (lf 16712130791) (lf 136353669906516)) (node (node (lf 1417261) (lf 8781541966586139164680) (lf 1417261) (lf 1417261)) (lf 794713) (lf 3244321) (lf 125359358771296))) (node (node (node (lf 1216014783430770704) (lf 138001058545686) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 136352328261814) (lf 999880488116797460) (lf 136352328261814) (lf 136352328261814)) (lf 6913040483) (lf 94568469331996)) (node (node (lf 1261056275651919880) (lf 138000521297968) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125907571876035) (lf 828753601907441700) (lf 125907571876035) (lf 125907571876035)) (lf 8523735087) (lf 125355869110316)) (node (node (lf 11476983971) (lf 101164196823048) (lf 11476983971) (lf 11476983971)) (node (lf 16040714439) (lf 7969885260326791331908) (lf 16040714439) (lf 16040714439)) (lf 2089211) (lf 139654620758136)) (node (node (lf 8707709976289488486564) (lf 7969660049559096819724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123159866671304) (lf 3408193) (lf 9371972930014716657754))) (node (node (node (lf 11879456909) (lf 138000118136864) (lf 11879456909) (lf 11879456909)) (node (lf 864795044787617948) (lf 828753600967917590) (lf 864795044787617948) (lf 864795044787617948)) (lf 1099008066820260036) (lf 126454307012636)) (node (node (lf 837756402579759250) (lf 1130534361910591562) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 113263121064130) (lf 882795693897973796) (lf 113263121064130) (lf 113263121064130)) (lf 2007267) (lf 105565599039546)) (node (node (lf 1026915284114751620) (lf 7231871349203642138632) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698569875) (lf 1720444884563640414) (lf 8486403099391829803072)) (node (node (lf 16040452267) (lf 747674510937079820) (lf 16040452267) (lf 16040452267)) (lf 9224362949183415074970) (lf 3359067) (lf 1103472077786349576))))))
set_option maxRecDepth 524288 in
private def p23036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168a2cfc59f0b05237628d859f0bad21ce1ae8872919b04bc086805f0096182e2d486410b4117ae1a788cc8b2f17b402f85970b5d171e2e3860b0bd523362b0833c913f15b42b1855f0a22141412982bd054521ce2b0855f088920be0fe81bc8ba300f42e8882f040215b42b1855f057a0a8c153824d00c2217c4428873019200ec0118844912f0d0c2ca486f804600ea41ac34f00d920be6078c03040215b42b585630ac2157c11e8bf10556062c0348145027a00140068157024e0d0441a888110de20bc44c88c711ba236408683ed038a199241ac835098a23ec44f48358ada15ac0938561105a225c436887f119a233c0e3810d07da19922e8c201106a055c47f8835040223bc2e88141121600ac01d490b90be21ce40580cf110916b62d6880a8ba308042b685630abe242a2d6c1a711d9165602f85ad041604e62ca85d0826f04dc4398139109d04de09a813710c920d6100856d0ac6157c41a82a705562f4611e82bc918b13743624835906a0804030814117a2062c11e8c0111890bee17d84a097a3215443c80c9019e20fc40080290075241e10088ff847a062a47dc1a1098a00ec40948c591aa068440548358ada15a4100883503be2312477c56d0ac6157c030890a918b0014454c08100ad20d62b188c4807b15b42b48563007a20d42c882011152077c462c15f037922a62c8884d11dd223e18f82ee909b158c2af82b9047a0a8a2c8c8351152164460688c5032e300440f48358b22303401e81d50056238441a88c5033623ea41ac20102ae2f440c54591807a303c447856d0ad216440f28835028221a406780c9109920d601e8c0f03ee158c2af8834909b213440f802f176d20d660282a68b73190c2dc4591906a00f4607888f00e62fec0fb81bf0ac615842af81c9037a22a4004800d0032302443a810d009216842c885b718220a9c034814502820d04483886911fe02341f680e8982300f46028c0f8ada15a42b181e303ce07f45f94c0d807a15b42b485630abe018403182a7042602040f181e717e705640de403d91de158c2af8bf3007a238415c82a711a7018410d403d9806234c01e81c11152070c41a8bf3111e303440f8c110282303a608c5630abe0aac11f8c0f819e21a2606c02b181701f401d4c09827a2f5a5f9c03d1806234c031806703ee23840e081c3115220d40158bf3111e23ec06a80cf109a21a4603c08f017d2fce0318c0311a600f40fb88e1038222a40e18835047e21a4015888f019e23ee01d881e807b301c47782b911c223ec01e85630abe05e44548195118a2fcc11e82aa980f23ec2b1855f054e2fce01e820103ee2314470819502f222a247dc56100c205140a0813d120e21a45f988ff176a0eac47d4c05857223ba601c56303013006010803a8c4f19243134bff847e02fa5fcc5630ac22fe20c0c1fd037105e60bc800503012ff6197804097f704b42b18561025e04c443a886917f3025c0834bf390ea223c5f9856d0ad615841f6866517ef049c5fac1250052015a5f9c1090216043442688350052014a01ec569007a13f60fb84f4807b00f45f885630abe0a8c27e881f11de0ae4470819b034223145f588a889fb13f401d4bf18ac6157c5f7c06100c60aaa5f6c20117d7055c0c5490b857a0a9a27ec5690a1a13f4012802709090a962948581171a153201ec2a50ad2143427e848108fe00f419586d4807b00cc01e890b0a1a141418a88fb087e2f44251403d807a207a5f4c00717cf00340bb4be5804e00f2481c5310b02167e329859f0c8b19142b342a5854a240a5ebc5630ac2041a481c90310d215842af83a70752241c47d814506ba11125c8c52917212f4611e88ee854b08fc47742a3854a019c15145d58ac6157c10284eb00d20a9a2cec59d0ba9058e0b081630a31155e29083d90aad166e2cd863c8baf14a42c1459997a2175a29bc6370b32178415743ad8a6e0bdc1d644518ace11445eb864697c7150429082550ab52f86309859b0bc60ac25efc15d001d2f7629a858297b7053c1584bd9856208cc2ee85d38caa174a5ebc6490c1d154628d855097ab02ec11945f38c7217ca2dac59b0b692f4e01c83c3128917fe32a85fe97a319543194bcf8a42155a2fbc6550bed2f365e4851897970864108806c97930024005846e978f14ec1df8bc581760eba2f4c27b0af5163e28384ff07ae155a16dc2db000217a4320858e97871134308c6370c7218425e0c52308fe15d41cd4bbf8006002c1764bbd82b605645d74bbb975e05645dcc1fd036d2ede041803a976b0d5c166834097671edc25d87b2976302b4004817c84e3158c13a8270975f158c1384bad80c2019421e4bab8abe2ea613c857a8c37159c30d86390c9505760ad815d0a312e9e1ab82fe974b14f421d4ba386c201b25d0c09507011576290855c973f204c1f6881886730b1c19c443f86a20c0618f82c5060110ee21f806908750cb61a88327060100f6042832d00790ce61a78338973b0d4419382fe9737159c15786470c92177a5ccc52f07a215425cbc5670bfe19543224b958a36153c23a8b938c6a186632486189723153c5c7c581171b18cc5c5c6550ca52e2628d852d078a15425c3c09f02012e162898509094e1284101818a9707146c297855097030de41bd800e96ff087c1324b7d82be07ec0c941a9830606a22a6c51b0a99) (q (ReplayFast.packedGroup 6 0x207a403c0791031201603c8816900701e4409480180f220423fec079101d1fe603c88068fef01e440247f580f2200a3f9c07910011a1603c87fc8ccb01e43fb45ad80f21fd22c8c0790fe512ae03c87f8893b01e440e41cb840a1982091c27903bd048609185790241004628885050022210424e40118abe158c00882a31116004444f8591119100460fb85110a0a157c2b181cb04a60504153888b1046209428285110396094c0a0856d0ad61434093801110e616b4255803d10721314456887f105a232c08684910d450046440801110fe164626284f10b21004641185050a22072c12981410022072c41180830ada15ac09385610ad2158c464886f10421a140d788510cc900460fb808300da0d0c1f688bd119e20c40f68073119a004401d48239016072e411856303ee157c15c82a7028a018461c88ff109e30bc0e58c03110a06fc002803b00f21fe43fe883b10021fcc0468019021a01cc02480e90b4216de32085b6909f158c0fb855f05720a9c030884f043630042b6856910a321140f2484f80f22292411cc3910b230e42b181f70abe0ae41538145109e216c428856d0ad615840e581271046043434e48af80ea071c00c8048914b201427884c5103d0bc600582f0913304fc30548858ac6307a405c07910152206278883890f70034178487580c20194222460983fe13aa2d5c067088910ae012803e80bf10ac02f85ab0c1121360108c0a908b00945db482580422eda305c0870ba30d4c036404d8c160132022c027008916b61b0884c893b309c61f82b904a501e6422849d0b5a174403c45ad908a16b42b6855f0ac6081415382ab17a21274412819b093b211424e85d1115e23840cb8875098a17ac46c4875918e07f444c449d908a0d5410288df10ea12740cf88ae90eb16b410283550abe13ac2b182ab0a1a141417a88d5094d01e60cd8078908b16b42af81f70ac60a9c15c8845110917be32185ee90d3085c036486783ea01b2426c50d0a0a157c0fc884c839707cc0e54865869e0cf203cc079116121860e0805290af0d5428685050abe30740ff884d894e13aa24ec49d09e2235a2d6c8570b5a21340a08885019e217a2d7c5af00bd216e43283ed10c120e641c88748b5b16b40a08881019e216a24ec55f093916a62d4805e8b5b215c01b88690b5a08f44524857828221ec42b819f10cd222e10a8c0290f721ec067819f111521ee067887a98831224275449d893a13aa452c06717d521a60d081a71149216642c84c510d130fe2af856303ee21aa422c0d5019e211442f8c3d811e30ee0a080c09133158c44c8bf3118d30e611f889e986f023c61b4c2f82b230ba61bc143018130d60ac81e28bdb023c5ff45db8bb617b20e5c563039606e2305c60b00bd30ce01581cf186305640bb4c2f8ac607240dd4907840613d246ac23d11a922260ab890690c722244314c2d8a96097205fc141017d30ae202837508460fba614c4230fd5309e2af8563027a07dc15348938a36224a610c4e30a1a14146104c2580123022611c209056530861a884a0983f07cc0de4c1d8ac6304a434c4f110d1176632485d898370d4416282fe983301fc0ea821a982f018c03082a6982b18dc2f04c1382be07ec0de4bf983ea062a5cfc54f11d3159c31a86490c8d172631785c88b5718b42d548899112214406d87f69113034c06887fc90c7218c44480cf102d238e030886e8187023c061459b8b3617d2460c1f517d5227e2af856305720a8a449c5290a9d1806324860090f3136c27a46378c7218da438c353088917f62fe86150cb517c632485f090db14cc213858290d704f41554855895a2e52420c13b17f120fe10f82668ca7195432985d6907321b4262887080a7081c41c85d100a622c40ce88ec90772e7c3fc48398ac608142af8839054e014c2b68207057920e61028053040e157c0348141028a13ac44f849d1057238c47483ab10bd19861aa806c80df07a40f588ac80a7081c41f80791072014c037823d0cc2200c412c1a7118119860118c1480df20fc10380791072081441d88ff180615842af856305460aac15681450cc222b403788bd03d216541a58347105519860c5800502ae3054412881d03422292029c205107615b42b585610abe158c0928841047a2fc4155818b028a001402988210cd6199433080bb08522192420c85710f60324420483b8abe158c0a0823f055520e61038079040a157c2b1813d18120aac0048003047a305440181770342224a414c091181120960d181a7100620040ab8176904320a441c88210216209241cc113021a20e2414c83b10d60444414483f982630540018023004a21e45ff8195107e032442a4c15810a00ea5ffc14117fd225e44b84ea9827066c0ce881c91ff23fc427812f10a1304610388fa8b9719042e54c0d828a1112602c085064e010a5dac155092206122e2c6310b8922ee0ca819b100121e6012819510f122e60a0823f018922d62b08813176a204203cc03d0ba2158c2af88b5028208fc155806b03fa22b405f856100160d0426288b880df01bc03c48b58ba2215c43d80cf0192034440188411176008c0208329007622d40308065180920ae45c8bb5116901e603c8075100630044154c058ac2157c1d5844511792fee03482aa921701ec03c87fc91ff04c409a886a91f715a427a45a38c86) (ReplayFast.packedGroup 6 0x27d61898b4c93db27b4551811113e927b6089810b13d925362918c70922314a42bf490f921e247c486810d1239243e487891102222532487c1130216243a2fcc6190bf1348e205844e9a43135423f4d1f84f2085415e4d1d89b22eaa68dc54104aa156268cc0c912d1345e26c857a9a2b0dc41c24a6f875229ba570cae103422c2a689c195032e266a55eca7712ea033c5594a819502033c55e4d11934a034449f4c83819224fa5b9cb73019e03545094b73945e032c5334b2b819e2b2a52ac9a7151e032c52a4b29833e297a58fcb7316522c7c2458b2a96e7320c5b8848d16e5320e247849116f51836641860c9a1f0abc65cc5e50cb9267e0ca899e95b732e45e34abf8af61074176495d92b606744ae4ab9833e069c55c4967957e259c0cf8ada9a1b105c2bd4a4f949e248c0cf8a429a17066c0cb8aec9a1311942534cb98bee18325ecc573197104d609a8bd89a0f144c28b81689a0b04ec0604d03882e04aa680c41d073533e60108cf897fb009c5fe4ac5958a066c5604cff82c6062a67ec2d50a3133ee00280ac99f301f401f4cf7829e33d6625855299e733bc28c4cf184fa049c5de8091020d33be1ad82d5067533b619a83fc99d7181c31584c699d319f4052873a99cf0d9c1774ce58a7a2f3a671c56304e615ea670c4e119bf150c2c6464f8c9e0cca66ec0230081336e230847299b314a42a645f3881617ca5fbc5770aea2fda66bc46508fd31b6240847f006631b266ac2df05ce003a178c00305e1334e016805a99a3060c58b4ccf881e029465d4ccd8a7a1562665c53f0ab1332664c844e998f17d41c24129816604a2662c4db0b01330e1ea839a998328ac08689d09723146c5c84cbf88c211d265ec373070d2f5629d8bd499770dc41dc8386997330040f2459d8a5e32e2119c59d046532e611985510b3b167431f4cb7884a0fba62ecc5d0b2531a66348384988f146c6234cb583f6057c0c64cb383ea32ba481c4d109ba240a0b2c16502ce1462658c51902ce2eba657c157031932b609e826f01fd32ae298858099530ce41fd839308b20f9a653c35f060932960f981b68ca7194c3194ca39726153a650c8e91705156e12b855a866f0fb419b4c9f805e02ca64ec1f70541326e0fb821a9933184c3254c978402062a64ac4d700ad324e019800e8363054c0e281b0992311ac647c5470a3132361a6848b05f1322e09d8097018d322609e826f03fa0a82643c575024932165c18b8d0b05320e5c5857e9903117c23a45f386e217ca63fc6130cb517ce1da886d070e17cc32c4c7d883215ea63dc419073531e62a08558816f024407f40b1816e000c0584c7783fa0aa263ac42d067531ce1bb839a98e313542bd4c6f8a420bce13e84d70af50bae175800705e531b616382ec98d72f3c283848098d317d43254c67882a0ddc1ce4c6586ee0e82265c6070c56132a631c513090211fc01982c905d9318620b8c5f81ea0fea5e0c2e3178131762f9838698b714a42a84c5983fa0a9a62bc46908ce003a62ac37707f1314e28483f890d3083c4344c5184ea15ea627c4e909ce30e2626c4e900d9312e60a82b098930edc6224c4791d21532622c8e90aa1310e31b8550987f0d4c61cc36b00d930be23084ca90d707f4137886a984f000c0bb4c1f858a0c8417f4c0b805a0152600c52302f9006e03a801b00992ef620d812a970f04ec04b80fe87ef0fdc5c34bb181fe040c04f83f8974f00b402b4ba38662010a277c4ef0af523be1a9844291c310742bd48df909a048246cc5450b19235e16882cf0a31235616582ec919f139c2c648cd828201b2465c62d1193002405648c797fe000c01d48bd880a164a45ac1f9043522c6279857a915b01ac1b648a5828a0a82440c07f00562202445c28500d922160fb81450c1522060ea805690e70514439425180660bb20e5c1410395092612882490a3121fe1ae830690e708145d1485b86ba0c1242cc2c506ba0bfa428c2ef001a05f2427c35105fd076e1a8836c83b3076c0ec857a823f020408f805490770b14176483982fe20c600682ee905b14842bd4823977a05da410c6510541207e0158054903b05740bf4655804a00ea328c2050b19193e1a8830683c3008402a41dd83c215dc0ee464d8b16081415444778c3611da324c00902fd191e0a080c48c8700ac04080548c83179415842cb85960b2428c4639811e03022e3c5c705f118c60178bb08c5f01e441d462d805e05da310c06311dd11de28e8476870f147c1c3454f8a36153a2a9c51b0aa50e1628f838488f3147423c44738a3a11ca23ac51d08e9185631c86208bf718e42fd45b38c7216ca2f3c6490c8d170e31885c28b6318c42d845a98c8216a22f2c5e70bc9184e30a86128c0b185430245f58c2a17d2315c62f0c55188e31786228c3b18bc30e46258caa18922e0c62d0b81000632180008acf19442b3464b8c9e159a323c6470acd181e32685668b27192c2b344118c0e1042000c593000120660fe82870379120629184808b1b157c2c6439d8a4a0e721fdc56107f50ff62b083fc87ff15841ff43f98ac20fe223fc52308fd121e29184868907148c24144858a4612121d1c52507450e7e292839e873714941cd43a18a4a0e822acc5210ab1156e290855a880315842004011866a004240bc0791169204e29f8bce90230b345d3480f80f2))) (q (ReplayFast.packedGroup 6 0x19d21f9c3f30e512e26015805a9207105c13b8d5c8dbf0b4c67e46c3899e1b7a1f9c0b507e618466de8535801a001c30844c788c6137426343f589a21aea1f9c1f3059a02d419a8b8907e615e41fa8baf0a1614541118dd10a3e35943ac87570d861be448185350bce1d5432b8cc51b290fce5c480b50ac60fcc139882d0e650fce16683350e5e147c67584db0e6a0fcc25284f503ea34be043821a971307cc16680b5066a2e242bc83f5175e142c28a8dd11aca147c3ac86c30a52179c48186570eaa34bc2c04d658a3e1cd41f98ceb1a5f136c2504b898e5e0cd4166851f0e6a0fcc67584db094a13d41a780870676219c16980fb07f504a66978d67171204a2280c27701ea0fec280857a8dbf134436f41f3816a07ca094c27701ea04a20f9c34f067600340db81f31af134be004800b1ac9184616a82c71a5d02d605a82750ac63614308829b053237545d9c6290d3610343d846298816103c34f46119b0a158c13a80b5080620b43088dcd1b7e1edc3c0869b0ac609d4201882d081a1ec43dc8dc30a4618a45d94dbf8ac609d4201882d0816103c34f86a70d4a1a242948dbf0c5318fc2f282af040e077c0f1836b103d18466c280b5066a06b42b18275080620b430887b70d36158c13a8403105a10343d887b91b86148c3d98c2f0c5218dc5d9cbb3112518462b18275080620b4205840f0d3e1a9c3528dc30a52148c3508c2f0c5218dc6df40b584ea158c6c280b51b9e184441683f5175e145411482231ba6376c6c98dd89bb7373c6e682a89ba70184034833b000e0b1c02a81e508fe05f2308c7290ac609d405a8d851b9e184414d8dd51ba619d26ecc86900da375e04081e29bab104c6c88c389ba71844143870d052e1ccc396814b0792360c37946118c22370c291851f0e661cd46e883b71ae53746267872e8c231cb413a80b51b0a37343084dcf80c601ac107833b03c6001c02a4dcd842a372e0ef864303c5372629485511aeb21b431946118e66361433a870d07921cd4294861099e7133c64c44cb899e1a821f9c72f0e62137467540b59b0a09d426585231b8633cc1f982870e520a5c0da81b3069e0cec00580071b9602d41ee8259053601b406380851aea1cb2679c4cb036a372467981c909020b546de4dcb99aa11fc24382d502ea003a308c14b0c2215426e4cdc9001636f26e4c465090211fc0ba8dc7858e003a6e2cd9d0675370e2098c509b830dfc07e83fa9b7f0f342a84dbd869e0cea256c4ad0a9d33ce27a834f0c110fce2b185210a7a20b42c6826b07e633ca3f4c3b50fd136ee2b182231921132e19a81ad09950d5e2138cc8859b0b341ab833a8997132c3974d85882e03d46c24db9899e179a6dbc4db19d536d6299859e9b67148c628447588c2133c30d84749b63133c6bd4ceb88c2133c6754c518ac631426d7c5330852167a63fcc7f089936b605d859c97332e6437e4d69801e02b46b44dab80d20aa26d4c2791059369e04880ac9b4b14b46784da3827a0a9a2f1c5e3056536860058007016530be2678c2e9b3f098444d4d9d85aa0b1c23f4d9b82ce05642404d819b0219626ccc13b012e04026adc5291ab618a26cbc4651b2b14fc2504d938a7a233a436cb8b10d936466c588ce9b1f00cc0be4d8d800e05f26c5c4fb0af5362610981e68c2318442294d878ca615426c2c3fb0a0215846284d8398962e0a6c0c637112535fe28d851f0e7d35f62f38635112535ee2f3863519b1132e28e84ca9af307fc27a4d77864a12926bac3cb1a85132e2678461099535ce2948c4491d323a42a94d718a5214bc37e4cf784b22392678c3bd1889334620d8cf0990b0f4467b4bd98a6a3212562c56f17b12ae655c8ac496cb12d46684b5f96ca2d7a64ac08119292ed60f78bb4998710646614d61882e35826acc4151ab1341604b8d048c9b0514326462180fe18826b7c5610ac635b609e81029733146c5cc43f7827e0fda08fc029023d2e265c48d6700ad35ae19e833b06ee35a616383a098bf0cf419d800d05a6317c0dd4d67800a001c6b2c1b700d60cea6b1c5750b1a142413783fa9ac303d41fe4d5f8aee15d46aec0f507f6145c5d74b8980c601940db800d0675166e2cd8b889ab718dc2a74d5981ea34e26abc509179d3556258816f09a632026a9c1f503213546004800302f9353e0ab818e9a9b151c1298d4b8a2a129a6a4c08100b135162038d449a8f2d4c5ae84c516653516207869c9a872dcc4d24d4188320e7269fc54708ca128269ecbaf03922eea4a4c9691292032449841e180fa078269dc4131a730ddc1fd4d37827e02da69ac46d001d34a615582a904e62eba570cae1033634a246cc2a711b20a82699c65f02de19f2179c41b05e5064e0ab81928fa70ee41df83c50fa5250e1f68942870b101c1b983849a5b101c1b98d2c971b15fc5c68550993332642294d3188b215ea697c177090934b62f883848bc7184c2f14d2b901615ea694c19715dd00060aa80009a4f144c1d0498b83d607b44c54d2589aa335a0f8c5e5055d01360f8804c96c306bc5bf49ab8842116a18bc311062e26aa5afcd2516be0c745b04d2586320c6c5b74b65861e0c541898b64997b194c449430b937a0c2c4d9486190c21fda008c01110052a8e2038cbc933f11842678474930f119424044a9933e261a239c45f08e5129625485070949) (q (ReplayFast.packedGroup 6 0x16cc39a4cc984562ee2228c3730e5e0dcc2d98cc90d8635e428e84509af31e1c6b3c425080a14746da4cc999921caa228c4050846114206ec0a301b91836306844e88a3053c22844c988c21322664c5b319923572658c56319622ee205ac0b507f9357620b80f518c20ffc0a28df48be717cc3644cc986ee37a2638c40b1c11187e25e861e9483060c24946058c0a2902411cdf1177116ce14385b30bc30dcc39745b3999231c42b1852104ee100c2bd8405052e1cac38686f31c3203d44118377086e0ffc1dd8d6b0146053c05d82b101ba16cc2f04c7198e21c6a664c3730d861c3428e8bdb8bce177c5ed4c71850e35746648ce507b231c439b4d5d99920e0c3958c7184ee03d420b8de918e231841ff8bb9086e08ac7104cc986e6332467283d90e5133263618ce50766147c202870d029e108c6644cc786ea331a65bc56317722ebc0048cb6998f108c6638c2a99e3235c1834cb7801a0e040b244758a3a11d2638c0050012387a5ddc125024e00a40594b97840633fa5c7c47f006605da1b9c27706e6105c2b18d6718e12b6e21083ae9047105c07a833507f912ce5c7855086e70dcc143872d18e20dcc6f18e0b09661ca22ffc06906d912ce67283b307ea147c2598d910e2112ce672851f07660fd426a827707e6191416b85ff0966039461541a9841206a2301c09b017d113656d844c8bf7032422745f58a3635ca1b9c3730e860dcc7028de31c161cdc3a5851f076a131e2f3860f1af10dce39684c71bc61ca46f98281080a09dc1b9882301ca32dc30185fb178e1bca2b3c14f1aba159a263c5f51bc61ca41fa8405098e142c28a8bcf1a420ecc5dd44c78a3e0fd42028b9704ee381c6788e1a87d70fac2634e25829e3322711c3df0ab9388619d80071c3f02cc0924de981ea105c13b8de89c3b0dd42118bc697cf00cc5f382ec9c3731dc0308bf698ef31dc5d74df1800a00246f84e03801200341c04de98a2e0dfc5dc80051be1208e70184d509661204019882299e3088c2a08bb9001a37a237accf10de9386620587289c2f01942214c718bea105c6384e1586b20cea2facde31c1635fc1fa85f50e92378c62487368c9735cc3a545f58e66378c6bf85f51c2a378c325872897770b5c1f9464b87920fd46f18e0b19420a5c37945f59bc635fc70a83f51c161ca41e485f50a2a0fcc16b8d208beb378c6bf83f50e52382c32585f50c0a2eea5cbc0e5172e32da70acde31c161ce41fa8c48994b0564652448388ca120a624c52d1891384e26a89869c1704a47054e1199421bca707c4d5090d2f0e5e18550990f134436c4bbb87ea09dc1b98cb707e60e1c07282d70146380c5dd8c87090932de65b87349c1b001400682ec9c171ec4704c4050f5d34b66968e049c0f380c5dd8480991f148c2328c8e9c0b134436d4cb786e632da36ec4d10db91e7625a84bf0f39380e28a8469177137c60598df09c03082415743c78e4a1d441e3873e9bff35a40a28df51ad137a600483811bd11dce294852f0a561dca6fec3bd0e9137ee1ac835b03e536b66d686f29bf30f141df87509bef0f941cd4df586b2110a6f9c42708461d2a6f8c277024923a628d88e89bdf10143954ded845208ac0074deb858e0cea6f4c5230ac608a423485188dcb13443724de7884633240a787869bcb13443714de3883a31c613b85230ac631c26b3c4d51059343e284838b179d28fe6878580896711fc6b3848687d712cc4498d7d0c662e2c1f58a3e9bc3129c251835f05fd33c62978cf09bbf05740bb4ddd81460492663c6030bf62f1a621cc43198d376e26b8c509bb313546eac34f1b89374e0fa84f48f871ef420287c29b9f109451f4dcd8a8e11b428c4d699ad221926e0c4d708fd2ee65dc8bae8cf319e433d84090e8519e6202840d0cf136de28d8c448f071e1420287829b072e4c2a64d5b882a0ddc1cd8c67058e00c417744c78966356c263461189aa18423e5c5290a561f2a6b4c0b51ab20ddc20a8dc1069e0cec00680071ad12f76352840d0f851efe5c18d830c66112c5c58bdc8d431efc20686a09ac71cb420686749abf10541bb8ceb806600bc1d04cc7884a19642eb453589aa14d2651c5210ac6088c2a085188a6f14dc2a74c5f899e328c66d461f99b6331c30f461b8c36336a5cac4070e552906268864a947f1374298857e87e70dcc46242d382de2e52094c40708161eea05ac8650e5202d40948a3f05a50cd62ba8d5f18be0d6c6b142d38aea15bc1698ce109aa0cd4399872f0cea0fcc6af8635035a36da169c5630a7a364c2c6833b19de0b4c1fd826d0a3128fe05a8129066a103c670851f09aa13342f3863507e633aa094c0b509ae04a426a8dcd0e5e135426b87350cea05e40b780b1014a290451f84bd0e360d9c213872c9b9b02d426b86ba9b87109c2bf41298aea04a46af485588be14ac42a4dbf87921d3a6dbc627185d1f3e1de87ce9b23053c64c4d858c2635e6213844c9acf14545dd4d658a8e094a6aec5e5184531a62a0890387be2f3a462c51f18d114062b18500895b231436441f38a7a163205ac0b50c221ca405a81f3095a19d42b1841704ee240c6c88c5e895b07cc05a84ac99fb0f6c5e744ad99c20cd4256840f0a3e33ae399872f0a7a36dc2c644ad8d86103c28f85e70c6a0fce398872f0a5612b20f9c3f303e61ca44818cc5881e) (ReplayFast.packedGroup 6 0x3aa658c52304fa07645df8c09177531de56d899d09aa261c027817318ee138c1b64ca18a8e2c3c28c4c7786da01ac1a884a51a7e062a3dfc7bf12de342c56f4c7586ee1cda638c253188b026c28c499d933a2b6a5ecc42717b1310e28d877318892c3e1128b0e8bab17542bd4adb805a22a2377c06300ca13aa375c6ef08461baa3dfcadb0f7d2f161a78dea972b10ec1bb8b94961f089c0074abf86a60db24cecabf03aa013c13e84d50a462f145cc4985933a2c3c0d38984933b06740cf899c978f080c0c64bc58bc2175427a4b9986da0d5427a44b38a5212ca38fcdf30e3d2e5621d841707fe03bc4774b8d80ce13aa5b6c52917192bf6130880a957f00b455f40eb81d6049257bc0f307fd0a9e0a082a695d3102c3dc4adb834206544be4abf84fa135429184810a1a119c55f4995865623765e7888b8aba150412b483996da123c591482393522cf40cd8b168fdb041c64f81208f9310745c0800f01520e723dfcb091a1626523dec22d05951ede01880b28127024c04a85188bf317e4584819f13291e7e08381208e6f105c1fc471183061fb236bc06d0c57013c668460786fe0fea2fcc19d034e25f22f0c41b0af507e66c089108237013c0f140ed84fa03b408d806d03f2078a1e0c2831115084e13e804f0426078a1d8c37d06750cd61dc8334875f0f04393436f876e0f0436b433587861e7a114c229066a0dbc14083b1050e14b439a85510c6617dc296872b075e1bca1d8c563016a106c29282770af603d41b58bf686df08a41b780b50836116c1b2836b028a0a0c036436f816a0cd41eb873284b70d9c05a42298452088c3884229866a08a412d87350a522e4c35d425b8bf2152c14d829706de096c25d8b5686df02d41ea84bb083614b42a686330bee317c1d882d701460e84379836f0a1202ec56d8500876314b42a6863d0b6a18cc2fb8c5f0e561bcc38d837501760ec418780de84530cd405a841b0bc218ac28b850b0452088c1ce80ab0ab605fc12d860715f118ae31585e1066a17e405a841b08b605141b284448bf302d413b837701ea2ee400687368bc317e405a82950526178239bc41b1ab231d41ff45f98bf21c4619a80b504ee158c20d85250af618ac37a826d17ed17e619a80b507ae096c13b8563083614942bd862b1af203b407a826f055201ac102833d0bf11bd60318061055117e60bc86070bf11b8e2628b308ca7115c280462b853602d414c85e08c0f05bc37145f995d22bf42628af68bc30d9461c43af8852178219ac729066a088c1d78607099e14745ca8e10880f02ec54643358d760cd439484cf0a3a17e42038daf0e6917e61d783350bf21d2c2948b92866b0ebc3948297066a1474267862b080e3842315c6bf0c561bda30fc547094517861ba8bc4875f17841d7461d84ae1562303c22b0a2e02d420d827701ea31841ff842d1c41178611580b5083609dc1368bba875f0ebc2f045f984ee02d420d80f5104517862fc80f50d861cac28e87350bc21ca2302c54119f917e605a82770836208a230c53308c215fa2f0c4071b5d160665c85808a7714fc67e43af866a17841d787bd080e1eda1d7c29b066a02d429e8cfd052e159439584070db21d843c7853b0a020dd421080bb02de12f41d785f9197d178636185e10a7a1b8c29e85430a3a1f24303861d1aa917862f08733016a33f430283750d861af436a82d90c3d18161ba80b504ee0cd42908cb701da039428e860508421402302c60507dd178619a872a8a03313c2c64335816a106c2178d61066a140210ec51b1b4902d62f080b5044636d410e83c51b59192e2358d348bfb10a432940b5816a0f142fe462b8a5e0b4a05ac5fd016a1b042968b928bfb02d46f445f3806620e2230c5fd075d04a627c83ee816b36d41e880b51b6a04a4228c529188504a609482810252114414386fc88a336d409480b508a20a1c5cc8375178d11461f482871be50b4e23084cf05a504a609484511bf10dce2948d86825302d46da8129052e133c28e8373099e101428e8de686e710146b94129816a36d426784051bc502d605a8db508a204a43df8dfd050e37bc3a5851d097636c2094cdb506e60ef46e440b59b6a147422880b50afa04a43df86bf1bfa134c6f7864a825302d42be8db50a3a114409486bf1bfa31c4269864a825315f46da827701ea105c09486bd1bba17ca094c27701ea2ebc0d6841709a6386428e860711ba18ac2108ced185d02d605a83730f7e0a5c3a540b5994236d428e8451016a1efc35f8dfd0e221bdc26986f4816b32842be8db508a202d439b81290d7e37f46ff40b584ee03d420b8c77028a02d2650c3731b6a11443df86bf1bfa37bc6ff47bf81ea09dc29283771ab235742c48cb08deb1efc65042d389760b4a1b9c7350dea364470286f506e61cec205851b0d863122702c6f506e611443ab4dff89a6147465086f69beb13846708df1910a13d25c9c4cf02de12ec5c946f58dea1cb26f4c4510ea11bd61b986c30dea36d41e4840b052e378e28e8e109b6b114439946f588a21cfc26782971c32147437a4b938a9a2e4c65f4bc7978e17dc3194d9186e61d326bcc2771c35359e1ef8ce48b670a5c2cfc2571999114639683730e5e0dcc6bc84510d86359c395445188a235e4299851d0b66148420b8d5d19c60ddc2668dff1ac23864210859e9af3)))) (q (q (ReplayFast.packedGroup 6 0x1f0e0e2827d01da1354000841d05c21e7c174800f015204aa3cfc46902e612023a4c0ed083a203a32ecd9b03790f1e27281bc81db071426a83c7130e05cc0ba84651a4a09f40c280010a46318c1308041101615ec13e804104c2202c2f08bbf0f6e0bb416284170f3e09f440585e11b7603b437a8b9881db09f410b81c91182129c252850b09c603b469e43c7830a09840e2827d0002135429183c70cba1f0c0ba80411a5519761e3880e8a6f04ac0938091193d0f1e0c28261038a09f400084d508360f9c3a4886d02ea05cc020865d040e32cc4d583c70e6a14a438688ff0a6d1e7e3cf865d042e0db2436c27d0f851e7e034879e8e93106c26a88d3038a28040ba817310da09f426a847f08ce1d22500ce0f10db071420d83e7030a098400084d510da05d402088d319661f4c4d5cb15134a067c5ab486d977e1edc13e81e504de04823e1c4d50f85203e0e284d51b651f0e27b87b188d225923a4cded001e03c469e465d83c622b40de45dd89aa07940f38485041e11a40de45ab960a27140cb8b2489ef07940f3820f037907160e28d250b560b8426a89870066119440781850a4605dc0ab8bc510da17741e28de50e2e1f0c3af875109ee1d222d5cb8f0389086e1e887b0838b1ccc40783af038a203c1d9821b030a135429189ab140216ac1bb8c6718e604641708cbf1a7516ae26a81850436203c1d981c50e1a0d9422d84210bae19742f282af040e13d42d584ea94031784500850f18f5280e25a877e9357071440783b3043623fc4d58cbc838b203c0e2875f077a1d4a0e2c185038a0f144074a018c422bf24fccb7312be320c492486d9bc2151c2ef82a2901f1cd4407873280a71fe40298590901f061429485510c7e179435d8e010e19177e2b182770bc117765ca8c7489ef203c21285df0bba179c5c584f70b05071638b8751101e21b42ee41c183822cbc50181c515e107064fc81c1038e28024fcc9f903862baa00ec7f9003a1fca658c0250081310619d846718d9181e25f872681e703cc3034c038a6a0cea2ddc06b0b75173628d85cc84cb06bc1324b8f89aa34945f389868c43009c02045ff80c217fa10dc21b0836107426a862117ce3494469cb99116b1bbc27a4621971e086c00084d5130e106c20e86210dde2e623f6c06711a5086e45a8a6b083a2e3c0c284170002086c03087ec8437107420b8a6b0436019c3f648b5883a2e3c0c2841b000213544c386210dde22d25c7c41b0169259626a84808b77019410d4185800213540c2841b0b750616000818509aa10742dd40539806014c0e187f68b77148c13d8964830b09ec00084d50a4616ec0c2857b171e08546074c2782b206ea5c7c27b024e04ac612862c82b714540ad8b8e830b16ec13d800109aa0614613821502e620bc0f14c278fa6309a456c063115930ce09e8106984f16ec5358c9f0b7629ac0c28417000204840838061027610ac1f3843e94d700246134185816a061468f4a35806611fa2ddc27b0002135429185bb12cb15ec414c127105204aa47fc3b70f39215e28d8d7a8b8b0cfc23382c7090916ee00085bb0c4213544c386ef082e12042438b9908ce2efc10882ed0b8a13aa310c41709aa120424384f508ce2efc043836d05da171603480310f3d16ee26a800104f616a405a443f887e28d449680cf142d16a610a81e6887f03ac4a280d514d503ae06480cb12c900060758001087e347c676443f81d600040c2c28104b9055612e8d1e800303ac13d8cf909aa148c000841d0af614340aa8987090a00b40c287f304f60ae43fc801d03be304421f8856830b347c310805682ab03ac29184d504f6000420e857b196205543108d7282ab33e4075852309aa09ec20e857b0d0a111c61987f70a1a141428782ad02120ae444487f90fea01bc48581551b22045c2f6825d11fe08bc1448c1102a216fc2dd85c50b5206141a18c409b2313541d082e11bc213d41b28c769ae700ac68f8056996303ac29184d504f6000420e857b19f2202c15c8cb1024a0f942f68862996300ac26a8c2502ee013c5cc400189aa0004707802d112f0bb4233848090c308543fec82f03bd17361fa8d72803b0604430400181d609ec1568cf909aa148c0158c33003a106c2f085cd0d0a202c3fb8d250002045c255812f04ba327c0048177037e08543fc81e91216304414488968b9b32c456d401d81d613546c3804f042a2e62000cc33005609ec15684d50a4615ec2b087fd10161fdc2d6801d1b2205dc0df821510ca1fe440181e911120b043fa8125121630241058089000217326c8c27b184a04926c3c02b1151360661d82529af32e046fb4d598a1e15ea3eec429084e1f726aac9a51676066c58a4ced8ac6135429182770bc202d20eac201031903ae0ea80eb09aa33b4015817708d211fa63bc20509d52ba65748752901f380436345d58a3613446be41d581d6349467c84d50a4609f463b81d5083617842868561090a0cfc0e785d510061fdc262880e83ab013c07584d503aa121a69ac30d1371342e1308b5699db03ac7074cb7882e0dfc0798cb7197f38541ff4cb7882e0fec079800e8f9b0dd41b887cc98ef135423380eb08fd267607783fa83ab07545cc42338a5208cc62d40eb805a1354291899d130e31dc20d8adb04fa013c0b981d503b232c427a8c2105c21394007806d0152) (q (ReplayFast.packedGroup 6 0x8c20e3c3510609070e0d88afb167a065458b41b18362068c0cc8b0883632bb40ce8ade82ff0f5c5e7415182a2044408589f282a327ac0898aa0821304244ee40898112274a09cc007007d0426519810d1445022650f810d145901ce0b7875680bb1be40b786b4809300946ef4047833627fa009c2ad0832111c292807317ca04240098397008e218c045804904f615ec04481c30572091445781c70b4a169c2e0813902a2017410540898062135c23e817f001a339a024cbe500260e5c02388630832042415684470a4a02240df8ba909b2012431881c2809301cc00c80490b4216942e585c102a204b402e812f0262255404880b704c606c416180db04de2a12161ccad1275022e68880db019e2a32044c08902120d9c339408997ca004c1cb80470832042429283090116306c0444245848a036c0678a88848b0b0c49e408b90c637ba044c08b0612116c03982ad088e091404481c3115e16942e0815102622f4a0e1c1c301b62eaa122c03100e60ab46718d37015a255409781510b7a168c45782448117022c06782c381a2266a122c03914d6070e4ba80d1126d029e0c8818d048a058a045ca89127a0c4c5434089806211f4428404b812602b2023c41900260e5c61b845a802f09ec093401397ca106400980d7002e116c512843e802f115c1c5801300e62f9408480470e92005c22382ad01920b0c19b84190096251c4fc813302a216f42dc85a3009202244998bc5011624ec09e826f1761022e0e182b90f2502264a380e50116312c4a1404b802601cc0848017088e0ab4044812f009502260398be51a0a004c161801702120ab4223838312ae253c09981510b7e16c4053808917fd0cde20c83d717c6116c49180d712890b0e06a801397ca011c3a4810905860cdc1a58013025e04cc50c8d05144d004e0398be50212011c3a482c3066e004c1568447009705442de85a300950d2e0678457144a036c50b4337866e106422d892f07aa0f5c1c58c1b12520eac48d8d05123a34ec6258a290d290b0e5f280470e920b0c6828aa508ae0d2c2f7892b92360eac49745ef8bde0d2a42cc0cf143517be18a8d050612306c52f8a1a869734141848c1b12520ce60678a1485870c2460d807317ca0424156844710b204bc0a885bd0b460b0c6f4892885870ab40398109088e2f9442c812f02a216f42f78df705860cde22b8a251bcd0b0e69d892f06720d2c49582c3066d37de15680730212111c5f28859025e05442de85a31bd3004c0254de7925a2a9e068891a94530fb44954a258832115c0a1839d06f6030242cc309183637a2084c109144a0c2442c8c1b021a044c5538a28943304cc0988a18954f044c68283091836033c5534a5f94be0eac52c4aa7942a0c5450d410990b22f94084810d0226106448e8aa71549356e1f48100954f115c084813d06ca0dac5e283c117612a9620c8de690b310641cb845b028a21641418c3e90b310645128be5021204341cb845b1a6e356c15a8859129e043455383131549356e20c839708b6042469b852517ca04346ad8def057a17b44aa4def856e22c26f4c91d1453288c18a8a289bcf116c1fb839c9bc70bbc00580ac9bbb0aec4584d5b9ade12aa531cd5b07fd28965128397006204245f28da70062298a6dac31f1835298e0868109015a023c4aaca6312a92a9e0848aa694c7036c068893292ab25540678a62944b28946a083d50e3528965f28113021a042420c838b08b60fdc48e80db144928460018db49247050c062479394221e4c4914dc98066003c170817e9b6b002c17747bd801a002c3de4ba3810a2e8a356c02502fa37040bb468d8d5a053c34641fb82be07ec0c54db397d60094031803a8f1b008c05946b1818a02fc0308003007d1a46358878d02921a42358c14f028e1ac2091c4d7024536c6209842f07f536be1018190954f044c0868a531a6e2a9a0c9c203032536b627084a082ff00cc0bf4da5806637846cdc18702ed0fbe20c83ee85ab144c1fd83ff05aa3852630c56118c136462f8860f08a536265c0839a9af710242f34d7989ae338a6b9c491091a2d322e8c1450ba1216618f88588117022c09780e8942303540678a109a73105469c4d3d851a0972630c41710592eae0678a769657339412e4a8f89ae2eaa2c4c5090b1231824d3ca8f1656269a615c0e718552b4e0678ad29a6b10742f44d2d85c6348268cc0cb1a3108c610f82309a57135c10a84f49a4f18d4676c5f11a29336e26c8cbd9a4e1212654c4d519070b8c66b44c9899e132263ac55f129931ce2678cda81e7105c079479f89b21e7a626c41518e504d6097813498970cac6544bbd8bbe02d2057c031177e02ba5cac46b05fd194629e865096e7116c20c841b01610fbe1ea845a86eb0dd407383ee965f06b40ee4afd80620bb2575cc4b0a9d28062738c4c935f10cc46749ab85220a3c036420d8296103422741e583ce079410681bc91a7013c6c44897805a00c4090486d96be26bc69a89c480fb090428c405780fa015a407c46705c211fa3e1c897090d1dfe26e877e8f270354064893c8937126c28c474984f62ef22eec6351a5a321a0e2c78f08161e4a0c2c547094d03b61bb837b020d00063a481c504fa061400084d50a461f0c2ee817504c203b42f08041101503b60e2800104fa1d243e185dd02e603b40ba841d1af1) (ReplayFast.packedGroup 6 0x169a2edc4bb0fd516be0a28442891309dc2b1852511c10cbe19787c8865304f409042f982ae221a09cc9e305f204e40d3890c85f3275c4f18139121a067c0d289d313a2230419489ce857f058c0c64139810a04e44f2880d0cc204e443d4243804e00ea0f7c20500d904e64f181ef0912122c4ee8085027107be0f789d31086209c4eb41ef848622cc60289dd069a278c5f289db061a0afc17c85db010a273c4068cb513aa07bc42e88950b5e20cc43389d690bb278c6a98d4f10f9090e60284db0486129442e802502ae003c23584a10a8e2fb242ec4db180a12944f188b3010a2034433887c8653033c441424390ba274c19481f704850ca642189d684870ca44ee885d13a6090c4e6880d0756210c4f0860b13ad22461a9845708792176004820110ba062a194c35100160bfc12189cd114e0ca444e89ce90f708144f2424390f6090c0fb89d68487210c4e989d9048622fa43dc8a310f6274c44889e29147019443d89d31146243446389d8912320340ce819f13ae2244486487b90f622da24fc499093e146245fc80d018922de004818a8937125c24d48b3810a010a451c19f13c5203645189d3116624344f188b7101a275a45bc9e3114606744e948b393c6228c0cf89d282cb05940de48ab864a071a453c8a71219228e45189cd00c2019c455890d0076001443d818a9157228c4e6806713b222ac1218bea9147228c4f1890d00ce06944e889d9047a2faa455c9d1034a278a453c0cf139d219e1b18866911b051444648a3939e2e8c44ec0d113bd0cb612585190596026c5c0838082730c9c09c832c912b04c4441409981323112448c08300d922361aa858b08ae110a443c2cb1925220e4ec8243139921f64e881a313ad21ee12189d890bb08f44ec4843833a278a419c07b139d209e4f1880d833221144e8480980da1eb61a988ce8f570f343e745c79592257c0698a6681b7034c06c80db1419124632f80a50d790d2620b899c80e30afc6464015802a08544048217042a2e8c2908261008623941b3885c802b23e41078215002a01dc03888771832209a026c5211b3d0056107821509e2005443b888d18320724441887d1b7a221a00ac4f109fe13ec1078215002a128c250835110d20134192834902ae300401780d510850d2606d88a0809b0d4429182ff001a001c5fc817d009a0a540de404d914e2254166804c802b083c00a8cb3031a32d4006889509e2229c6de804d898a227200ac87b101a13c41078215112230640e48883002a0c0c02688f513fa242445f88d111ee08bc15f834d176a12442e3404d8a46148445987ad09761eaa00ac4f110f622440e48215041e306444181bf06c60cec434812d114623d4484883311fa22fc00a83490099228e451819f1185228e0cf88ab098a22da43dc4f10a4613fc27d8525041e0bac18f84a110f606346c788919146067c448487b8a461494002887a91f308542908261034a23aa478c52119ed210e290826110852176290852510ba0ed41de873e90bb148442e894286bf0d7c18348b39166123424788f89167230c24588b290bb0edc3a8480d940a21744b688f511e20c4418a88f3174620324b6c30912d921764bd8a050612217460d880c90bb083c1a88217042a233442e4a058a4208541308a05063623aa502c21512f620262908261101127f6290825911d5220e006800715892176290888304c22172441c521019e0984441497b8612290a4b6c5230a4a0baa48bc91715f62c5c0cb89a8922f245c0cf819912dd245e56f81a512f9208e09e8270808f011c4118917033a2452411c19f034e27f2023ca05008e24622fcc5f910451e4e4b5895d0f2625244b6819b12f51e4e3c9819f034e032453e47938f260674064893892bb2ae44ae8968950702943414a4f82b605e2524cba30951287e0408abe943306640cf897892b32864556819f12b128660d2819912b525ae527896b1262066c524497b81922a2a4b6c0c91505027604e80fe92d7287c0ce8920895312a44bd8a1912d612a44bd8a1912d9297e12b855c92f712a40d181a5033225ea4b5c19d12d5178e1a985ff0885113e0a785e3089d290e04180429483343c1ef4a2b881e1ed2514c31f08fd289e28d8b9a944b144c2848dac870f0dc41db83868b332e0c2cc8b7e929f106c4a74a2387aa350250fc19f034e290a50ec50b0a2a12824f7ccc1143904464f78a9d022228aa50cc19f034e069456e49f1822227c24f6c4f11a7d04264f68108942b135427a49f389ae09d40f149eb8a16352a4f4c41307fd266e29f8457179d08b6006800b0459255e26b882c92ab360c639494f8abe15ea2c0c5810561251e20685e68d831d340b786c09287149439c461b899e186a49dc52f15d5221e26288868fa30f443e8493389ca13d229cc5391481247626a85a509e9246e6d78d5309e922be6fd8dc490a3013c0f348318a4a09f4470469582de267a2f7c253028231c406045cb800a20c22e0c201047a33fa2dfc4d9090116f626a8df4895316f425489768b7b16f40cd819715e516f657281a1162100762b6856903be00722dcc6c5035e1c222d8c5750aee049a2d3c5250ac210542bd45a5910a07ca2d1c5750af2078a2d0c41d1b11015e0108056869700c41cd4337812202541fd4313883a0e82161c113021627a20ffc1ff0379098e29c82318306))) (q (ReplayFast.packedGroup 6 0x304c24b86e28397151c129814103963164371c6e316b131ee2a38c7b031231f614a806c98f7088c1298293119931c61b387208887110c09f83fe98cb21d44394c5d8832144c235834b05de31ea3d0c727097e1e825cac4a509460d745ca4add83be2b740f1479b897e12ec3cd4c55800601445504c5399ba202a390c4bb097e1c821a5c34b0739312e36185e6989328341d047278e4e12e43ac493f86ee24fa622c351114930de21485d6985f02a45064b6988262da260cc187030924fe2928561127d1e460548aea8f1f0a2c03646938f221a4a158c2b10f1d305612e8b5694c70ddc531479b876e1e6a602c57509e91e8621487a097ef2f144304be194222baa2b3c4d30acd10e621c813d1a712f7e21e882097ab149469a4bd393be02d2312c29d053e30fc08744c98c2e18942644a0588322da219bc33714091e462048790979306bc6174bc1820e005a36bc433086a0a3c36b4ac38f7a0bba122c24515852ed6682812497630ef43d34bab99160492433c22d114920fe1b888668b6f14b4320405980fe01622cec4d71be90ec62178db107620ff2208c3fd06fa36f2158c40f0d2504d66298b82821f151414f850081d32ec41fe408d843e20fc2ce81350562023408780e90b6e10425d0c52b0c812e7e63183f8835312d40d44b9b845602b25cbc0fd14092e0e217858c96d310bc22d461f830e187a04cc09901812d8e13d82bc96472c0c4e18197164513ce27985f8966b10546324a7d832e29f2560c17f07ae14246a0495992b22adc4b481971581044e4ae8113008d2cb626c8830962f09f40ef4b118342260a584c5150a16144428b84a7172e2872565c1fd02c927be20e83a293cf141c28483d917810e1e20780a5070d1d4e234815709011b9e1de83b70dcd04460a28cdf0545042e4f781110226042c4f347439be61d4c3a14aa98b1a0aaa504cacb14120434554401b8262006a576c3d508320e8a575cb8107412b9e2b0851915cb0dfc1be800e8d5b00940be84650d59299e2898a668933009401d8063195e2f940ab8499092e1ab224cc4991b66009401d806315ca32ba24cc0250076018c6578be502ae126435646a58d361a946a2851e95cb055c69f817c95bf0e445d04add805605f2136c13d04da02723a9c4290ea51fae21487ea958b2da459a84c516c52ae60b786c8955b2d746b98b16954b0edc3a0407d961e01f2550c1210256105c61947a9878a0efc3d4412989b204a43cf8cd49537142c28a84a29517134c35d461b8a3a186a544c4b5097e1c8a543c4630a71039e21280e6950b1fdc4864a83831a32d40fa81dc825304a423f4a7f95061d02094cc5702ea121a073c0e7081204a2536c681014a1cfa533c0a10c9529865c58caa946f28dc68c8a6c943f02745e680fe84370f3410d458182961602470c5790aee0b54242474d8e9a19f40a587128d2f098447046878d0e053c34b450399de0fe20b2c50b0a06144428b81648fcb229c1ff47dd8fba1f921e8c14f07a1234e2998dc2803b158c00e47a580121e923f8c27b11a508a6238822889ff13fc3f84a1988aa287a029cc0f00a5048e10a81228b53135c2d44861882a315240bc33119b91fde0408c0a807b143428284a1064e128c17a8817007a307426287f687d7146c1f5482989ae218228fc51f1891079613c81e48f4b000c65b40eb8ada20a2066c0cd01d516a613c85a8866b0f1419a4225844a3732167c2c5059e0e823d0c7a5084e1e82509c17902fa05642d14a0d805e2f7a502c0ad016200c462649fd856e15ea3f8c5070a2a14343f849e5815602a4325488f858a223a451c8a319c10f461588c1507a1278e45f81e693c30fd42f34453829e2f8422949df89ae20c24eec18d196611a424049db89ea23044eccdb5094910de21b88ce93af135c10a88bf0b51275629f8d971a12261c1018bea835712d40c181aa93a70b941cf43cb829e0f2c69149d1843e2f522c1c533055e32e42c148678a3e219a4e7c51b1af9273620d845a9393148c68b4407878a101a4cec4d7175126261eb845a92f70d944b6c36b1355166e20780a50b360e1a4afc52518f925561fa8db692871f6c19d493f9abe207249dc46d037924360f381dd04ea07fa484c3e106ce0f8a3ccc3bf07720f0c3cc48d7845a235a47ec201032123e60188397177e02ca470c25304020afa468cabb14fe033c4be48c787ae1572461c163178d190628d8b9e889717d462d83730c7e112c32043d187a2316a13bc41d0256048413b80ec917f05e40be84d7186903d622280f5055522de2c5836118ed11be28a8227044a335469042678fb611bc5e48cfa8253175c32b85d90c0204a413348a781fe041409f83f8914b235c17f48a38402229244ec67f014a1cf2014c12700520492330c2790cc1225604881008fe3235c181474b8d222b22306c4250c19165e37e8753198e1d2a218c7dd0fe10d36218834880e301c41a685969107135c5fb487d90fa2cb45838197139521f650c8989034a2b9a43dc1471275219e20780a518b91f6e005800701591f466df87d081b3109c3ed40d39a86034c50980d9127d034e06980cd1249171e54d89c901962982045c08b0b8d21761bb852918ce0e841d982d712a9210e171839f0a263482419c4d90909209e2838509178108ce10f80bb078a08ca406c41d073a0cac189466189ae) (q (ReplayFast.packedGroup 6 0x15b41968c8f04720f8c06947e7830a349416289ec856306142a58001171e0ac447f87cb12a91f0605483128d2f335462b847e81cf039c0c284d50a461a5c40f87c105c634b440785130a1a141c61783128f831fac34b818501ce280c3e586930a960f8413087b50f8204a400587a508761f9a3e0c5cd0dca36da3dac7c1096a1ed23e0c4b50f81274e25a87ee903f1a5c3f5854b030a039c26a848705c60b7c4e987a50d2610ec24b826107c21f9e3a18b548d2f1fac073818509aa152c3f382e31a5a383c289850d0a0e1a5c40f839f07420ecc39a81410966030426d8a6b180a083c5ac469788de148c24b86968fcf1fac2a583e10fce280e24b80e68fcf1a4c2a587e693af06345e38dd293a7135424387b119a9270e25a87d68fd7061407384d519ae151c709832308ca32a423785230a961fac130880b191e17bc1f082f91267024c04d80d28fd713541b1836905160dca0c4c54709ca06242514323864612646844789877a0edc3c447c58dba0f2464347a789aa0946690825109011a661c5851881cf1f142a581850002181c07387eb0a52154425f863d1406184c25a87a7041a1a6240fc08f015a00bc48847eb897e12d45d847a39c2a35a2126c81f03c5039e30380e7030a13541e2877481cf06142a580010f8a1c843d187eb1a3e13544158607126609340738a6b122d039e0c284690a0e145428684d50a46244444380e6926713542408a6b0bfe03023f5c4d51056022a3d1c18509aa181c2a587d30eea1fac5df81850a96000439087a3051603023f5c1850a96000439087a31c1e0a2c68f87ea8f47135441580b101a51dd615c88790965039e0c284d5122211fc62b8d5f050212fc25a87a70f461a6407387748fb314543ec4911890e12041748c5682b714540ad488f934a294c06a8ac8905732c431084868fd729ac06047d98a0e1f623f3c2610162294c25a889c82b7056c24047d98fb2094a106c42704191f663a981d48f8b152c0c28d251c2600cc232854709aa1f144078de1161e061c24c831f18e210ec610880705fe093440083ab875619923e2cd251c2600cc2a384d505da318c1ee87d3058a342424c8805048e323a3dac40b0f691e8657284008d5b104c2bd4185830a099a0bdc00d000e05ea350c4bb0d5a1a8410e42678976099a3cdc7eb0fb10d6669c83590881099e25a87c48097099c025472789761a82356c4b50fcd071613d841701de0712349c4b50fa1172e1ce832b074107165fa8016830b06140e2828b06d60d94144806c838b061414081c505160612220c377082a076e3f2809107fd07160c284970d261b0c146872703b633742a5851b0a5a0f941e28c5b0c6e11046d082eb038a213c4364441830a125c2a386c3051a1c9c0ed844113ca02ac2e584a10c3e223c2d041c5838a164a220c82b016e10545314373979624cc03641db8882061414681db06ce1c9c2a583e30f361ab436187a1139a10841b947a18bea0ac625f82b08d5b34ac2e5c4db0965076e2e58441030a0a342a587d30d5a17fc34988ef0a5a1c9c36189c303b605e42968e0b0f422c0c5e186c083b71b0c175891119f202040ed85f510da07124e1cbb31b6d176e2a587d30bb5244613d8d02921b018470b45cb8a960f84220c441166a061414686ad0e4e14a429285470b960d9420c83a10746143c289851706f20ecc4528de10942061c276890d17aa1b0c41545cb8d5a06142e5869396da085413c84d7000a275c0408b988b97110459a86c3030a0a3435687270a52274c4f783c51055115613c89d688830614356828d0e4e14942a3851b0b96270c210844108aa115c4868c6718ba36d456d84a10e921b0c26d89110cae1a4c2f3444186a610842ff844118ce0ecc1b949c38d5a172c0c2828d0e4e14a429289c308322f14430890d15b61b0c3a4882b0766116a486c2151a5609e426b890d15b9270e35685cb030a0a345fb89d316da05e431087a1078a2c0c0d289c296db0854695827909ae2b7414083c693a71ab4390490d98a20f1a415cdb70d2712fc34947218a960f922edc5f5043a176a356c185092f0a2c1448b5886670a7c14e8b58863f14942b083770a31061619984210e42061418f84e109ca136c1b38b59087604fc1bb841507fe2f1462683b316da1cd2199c54b0e42061418f84e509c60984292854706d213b42788b59119a31ec6a68187092e091c415851917020b941998331071a27e2199c52d0666213435688e3121a0e8c36184030dc70f146db431f8e420c7c1b383630dc50c7e39081850a960984670831f048e09340c4854706ce2d6409e8d3918f612844e98331134f1d0c4d349d393a6238c04549d38a26274c533480d8a2627944064c7b864e0c94045431f8a8e128c2528a9b0a26094c0a080c1011e35dc18f839e98e314945c08ca098b314b41b3874b16da176c5748bc296b30d8c3e7c36900d91d2e1db84bb0f9d0616390836318e2061439086e386d216bc0a2837d853a01b20c2c72106c60612166c57709e9072e1498c7c830b3384638854b0fa60f84130872106d2151c63d81cb030a06240c38c1300da2cc416684ed09e2091c2a587d307c2098447388e516aa146409e874306fa36f41fe85790806105c56e874b0d8617d2166cb5909420b342628b50830b151c251818509e20c9c2fc41cb8a2a11ac6de8b510396) (ReplayFast.packedGroup 6 0x141c01d85f908d713c4196c8850b1903de23586ed097e0d8c0b0811101ee1914094826681ef044413a84bf06d2039c2a5825902c20d9c1b180ef09ae093430481b5036630145ac8771025234b4171832d01ee0b5401d8aeb0876030c4d346ed897e03bc3b8859d85c6383a25ac5170a1633fc54d416182221674073854b02c21f9a0d8c2e5005e0e8a0b0c4bf06ce03bc08885630efe2f4c08884bf06c603bc073854b04b206c410784f110d212d40b0832715361b9c48b41b184ea0da426b8c83049a07ec0da81b102fa00942fc41b189ae0da40d8824c8d27109c3cd416183f6062c0b0882281df0444073854b02aa03ba208cbe50bf103be08880ef0f3e039c25f812906ce152c12c8411031e000c1b4869300760f844d2819f1629191611586e6882310443cf852309ae039c2328d251c2628a45f28b09170a1914278849b0bf1191626b80e713b503be08880e70a96055407782668beb135c27a40ef81ce12fc1b1836702221674077886909e21d2c2fa88c115361b9c23545f5822216742a580e704b212fc15184b5064a0c9c4d281a515f103be088859d097e17d432284db09ca1bb420b80ef08423162376c1110bea12fc32284bf09b604442ce83670e863162322c3670e96135c13e80e70a9609643768645180a1c9c0be81571aee2cec0d389a48e4f09f41e646ed81ce077c0d8c1fb03611a86297852b0edd19161938499094917d625f83690bea0d8c25f40fb81f61e822fac111097e039c2a58645025217d4001825f007602c432383670a960f840694645897e19141b380e70a96097c3a583e109761a82373c8690392208a350c0b119d2294a322c0e710fe04422fac12900061e7c26b8279042a34ac02a81e3078207fa2f4c4d710d2280427a44b5943a12940fd882288d7039c1514111896a044425f846b0b331b9c133446b897e12d41b380e70a9611ac2cc84d51a5a0b8c35084691c1e097c2fa8395066229ac2e6c0bf13f116660888644896b12fc1b381110bd2173407386930a4613545de84b50b3117360888bb30d260b0e29689548113022416189f1153d11ae2358781097d128e1b489aa88d712fc1b384bf094617a437385cd0dca2ba408880e708d6310a373c4d50dc3107469682e3065a144c3e08c568b9b12fc1b381110d2604443da85cc81b310a406c45e98222099a251c4a306ce12fa251c4a3022212fc2f483b30c8a1a8669682e3108611a43168e0e8c8b1b0c35045e98bd212fc25182e31c1e34b423480e702221dcc322840312a9191626a85f5865a05da2f4c1110e4e039c3b989548aa31f5c1e487ee8947128c2a845db8ed60f243b2457f81fa33222a8c0e702221dcc5d9895489470444349446b93a60f244e144118a1a202c5f28d2084b72f947074111897e039c3bd81110822096c3c084e10a86228c40684a2882312fc1b383c50ef602d425f81111952104423584bb0f8d11ae3b1852f0aa218d42ec8b7f035e1bb2208c4bb0ef1044625f8367069204421b9c4d50a4617a21a4ce190e5903be5ac80ef08220d22088c4bf06ce0dcc3bd80b5097e039c2bf85bd0a86138445181110542128c25281f708d61d2c6bb8b9d0a9609646aa457f86e615fc3e287890dc21b9a2bfc0e70afe349416b8d710aa218d42e68ced0e8115fe36185f486e7039c25f87810bb6349426a82e71c261dec05a8bef06c60dcc0bb875313b2136c0e289ed154a146c3e28645171635c43a1857e93db039c25f87811ae225523c0c29113d91bb65ec86ec8bb71b0c2ed46a78d4e103c3dc46898f02103c34446ed89761bb24f6c28f16b11dee25f8771195216f43bd8911998a1ca23bdc0e71ae212fc4aa83b7077a0d9c39c477189761cba370c209144d17d607385f51b6e14bc370476381ce12ec37c46e189761dc22ccc7630dc216643bd45038826140a126c24d03bd140e283850291ff31d4000487f8a96055240fcdd717311fae2208c668dab134436a47e784ba347c15147d996920c544d247a7986603bc21788208f3b104c3f244bf897e1c6a3bfcd1f01ce30b22ccc1af0b311dd632584a28d331194407847f1bc2061c0f746078a4611ec34c45038a2610bc2818b82896709f44e4435f86be21fc2c643cd805600bc095418588ca34241628de081cf039c19980e7030a16f454441ef85c207ba15ac41b0bd10ac60318c0a83e30ad42bd41ef88ca0ba463840e781ce0d9c0c280e703e20ac426a8419065a152c000836b00aa12cc2918365079a00fc130880b12be181c27a8b8d03dd181e26a886903a61dd424044b386ca135420c832d0f3e2e044078b0f191e303c27882ff1a7d0f3610a8c0f17510cb600182e9065a2442158c18503e20ac4544432d901e148c23f85130a1a141c62442b189aa203c2a38d251c2611946d2423b847623520f8c0e70562152c0c28001065a13541b281f118ee13d2182c79f150a121a0f8c0e706ca0dac158854b030a000419686070f3a0f3426a879f13ae148c10387a70856074c62080111a620c1447f81f1015e098444741f18966316c436863f03e21dfa3d3c0e706ca0ac4434854b030a000419686070f3a0f3426a848104c21dd60a087d8879b061426a8d1f079a1dd2196c18509aa318c3cf85230a96151c6928e1308ca2efc05780330f4e31b41628dbb1a1234fc1e384990fce1fdc2d181e30fca))))) (q (q (q (ReplayFast.packedGroup 6 0x6a118c4d70461176e47485db0c8107f626b8063041e07f412647bb8a2a299a3dac7e90fa91ece0c180bb14f51ea655b8a79019e25da3b3c3b50ecd021e043836c88ef147423b47a78b0a2182393c3e70fa610fa133cc471a8a099a385c29f1401124e1f0872688bf117c24945db8a5614bc2ed46af840e21e2347c70b0d1e053c35741678f4e059c5dc81b711291e9e5d787a711291a3e385868e836f019c0db87a68d4b304c35243b9877220fa3d3c13d175d0c5e18b89488f370dac215479180d636aa218c5611a19036606c84308f17133c3d947219b7a1002385c149028e1e2a356c5610d591026204840d0f751c2661487de8e0310ec0988b54895726a456680cf1521036606c84230fc510c606c87ee826310c421187dc825f04bc09884ab10821992044c089121d1bfe55e819715010c5e51b80d510b105464368b5f062e0c2a089c11312d50436084890f061e054409c86ff021a288237fca31061e28ca368cad11366033c54940a78402029a085c4d508d21212044c10b032e0222337c66f16ad0f0e1e187a8891b1b44246848f169d1b46589848b16311b3656c89c5019e2a6235cc6b91a2625d40cd8af08d732c345888ae28b930c6c2e446b1851e202234dc69b158a172618785c88d3f072465244c58d361314186869e898b263c4da84c513591a7e4db89bf098a264234dc9c1132613144e5430b96be0c2a337c9f51351011e4ae8013008d174e5bd8b39098a2dda2e4cb7516d6131459b45b980262b322a8c85b194e07ca1d8c413076114e60358bfa897f2d3c58c848f16b9094e0ea8252892b158420b89c884cf099c34d4441888219d21adc66308121b6a074c29f0a8a104c14b842f170603a41ad833b0762002c07f446386ee038416383fe880f102434f43879922192c650426d8a5614a42a8426398060ec439b85090f4d097e5c884c116fd08d626888e88467118c26e8538846321a4428806c843f159425f41ab8af215dc65e41a984da146208ac51b1b7103861bb8cbf1a7102361e2808d0de5037e67c8cdd025502360d4808d01de06ac10f80df01de14bc2a6863f0bca03840a38c230d750386700865e81bf087c35c870b09a200e4338852f0a9a18f42da80bb01be038408a88e8843f098c2a5825f043e152c118421f843e1354291852f0a9a18cc2e9841918a221ec337421f8a5e153431985d30c6a17c41c384d50a4614bc20c8c510dfe087c11980bb0e3208d42de82b284c7152c12f854b07ca1ac20d5c367035203bc046854b04be2b345ab879b04c619ec0d5426399520f820d5c54b04be353c5b2871483530234297854b04be03bc2a686350c7618cc2ec85c90c46174c2038721035606a41b3854b04be08c61f186b0835305ac29184d50bbe14bc2a5825f01de08c42dc80010b7a098c5b081a90e1108c6613854b04be1bfc35c85b9035e32c43858039131906ae2a5808d01de097c203852309aa177c39083671c2614bc2a686330ba618ec31185c90c6a1764118826304122d843808709007206aa131c26313a21b42131c4630306098c24a82f70d9908c6077852f0a9a18cc2e986ff04621c52390c52311da0bca203c08d0a96097c3c887210f6a13542918bbd0a96097c2dc83e5080d16e661380ef19522ccc6a78b650b711c862a5825f0e421ed23d2c0ab0152315a390c08d0b3a152c709825f0e422be43d28b15115a0642390c08d0b3a1c823dac0ef0a9619123c8c54b011a1e44077854b04be19123c8c27d083a23fc2ce812905c61e7c0ba87908f4b065c0ca89a514862cea3cdcb570d6f0cac70742b383061c52046c72f01de1c3435b808d01de133c06ec91111d10236297854d0c6a18644cf85250f36111c20c808d1bb634cc297854d0c7e17940a382b30a5e153431e85b501760684070408d8a5e153431a861918e6133c1c182d70c7e179431e85b50c66174c2ec866f11d210240468705166a02ec0a380dc8f37152c12f867b15991de620688e88d6f03bc297854d0c66174c3cd87790d6e152c12f89090f491de62a583e1080f152c12f84070ef2322c06188de8f3703bc297854d0c6a186463982d70c66174c2a5825f0f6a1e6c35bc22913a22e4c35b479b883a09f426b879a8f6b03bc386852f0a9a18d430c899f0c7e179431985d30f6a08a436089d1029e308c35b47b5883a152c12f827d0e9602ec42f89de870f19c41c3870e8f4b23c447382f28f4305bc35c479b92be143c40583a1198633723c4cd630bcd1dfe18789a88d971344365477b94ba271406a8ad88d631de435884068ef3101c061888e8cf7051c33d477189a2251a34ec55f13bd05860b0869c8cdf2744337476f8ac62f4a30fc46d0c3d1dae1648ade8ecb002c3d240eb8ad603aa011c26b159500862b6856b0042008c095460d880a1832197c027065d1d8e13c882883eb07d44ee474b81862eaa33dc14f0cf51106204872a86b32d9c5b8830f138d02de220833b00d202dc1ac47278fa62d5a376c0ef1c1623a2136c51704da36c2352c1ff09491a8e28c82cb07222bf2322c3e116ad17e614d829900d9166620d87490122005a0e2c061038912fe6a286a504cf10243d74161880a1a7a088ca2b0d4503de1a98355155103be0b084bf01de166408880e70a96055425f836902c203bc08884d701ce152c12c80f71236099c0948d2d0006) (q (ReplayFast.packedGroup 6 0x11042db40e381d20d6c0738171099e273c33a870d01ce224c31e85b50a5211041bb826918be028c16b8c4d19860ecc38d81470072038a074c35b01ce03a433a87290e5a133c0fd40e986b6152c1db83cf01d21a9a1e7c729099e147a1dbc35b01ce244426789ce835314941bb850303510d6e0b8808c866f1b642078662865f0e741a58de307350c1620a846281c3105407042d38abe2f52163c405080d0ac64f38556855f35bc50f42a599061a62136c4d9060901c6186807084d3105442e426784fa315210fc2dd065d083620a833718cd06f60958091186505c60b8828d10fe14b40de81c0841721ac2d8417182e2152c10a85a91a3e213412e81e9847a12a20f2c25d16c505c639a81c102e21aec07388930c6a186434a41c180b21cba0b8c0590e5e05c43648d7105a506f616986ba8377001464b41718d7614a402c82d30e5d059611686de827309ec21840dd84fa1252057c56106ee328202cce13003302bc02c80dd00320b8c1e7401982e2152c3e98171003203bc2a582610c89037602c859d1c1e037409c833300b104e60b8805905ce0b5c05780ef12ca1ec428a85070376382c09c81648377148c3b287d4831b315c18f4059878a152c00c826102e203bc02c41658aa617743764161853e30fc2804105819629a2057c3c502c202bc077854b0b3a05c408283e506ee10546338045189a0d2c08880ac82c30f1426680dd02c215142af80af0032148c2a5859d053a05c41f28261052e01142e28b5109862cc40b281bd196a11a42f7417182c2189406e41058a36154c47481050c6905860b0873482231054088416181de1cc426e8b90822303f4231410588120582057c729015e03742a581050c5203a6074821e820b0edc07785530c6a17c468a82d71c1d02be057821b0f9603bc00c80af0a9e18f4309870d0e6a1cb41068674815f0f143e580af01de15343198b8b0e5630dc39a40af820a06ec13a87cb01de02bc47080e51222153431a85d9188e1c0c39a826909820a92057c105037609d43e580ef0a9a18fc2f286350bb2006408881710d1202bc3bb417185ae04140dd82750f9603bc2a6863f0bca18d42f885d900321c3415880af820a1ec4157820706ce1fdc5f280af15062cbc0c641118f9607040b8811083830b5c693854c8377383c07787cb0a9a18d4291810509b21ab42a5821f0be20b5c68a87af0bfa1ee20c6c2690cee0394044410581de04142a5818d03570d9c19a418d81ba03bc2a582c30222087c07481718d4e1374152415387ea23a209cc26d0f8a1902085c5130f4a0c4a00cc0dd092e0062022c7eb18ce313416380b680330f1406e828d0032152c00040199c26006410a80ef0032011415c854b00b30f945ab4045808a106400c82190086135402c852313fa14342c8868500261212022c019042a383c02280ef020b2ecc1fa87d0808b2efc70680af0216006410c8211008a063415b84d505ae016406e80ef0a461ab4146810504ce1822085c28101b900d6706810a8033384c2a580190a56037401a828109b209e40f387630fee042a01ac0dd051a04e406e80190c22054c077803482a7218421685da8273037414081710c220064077854b1a92054c09c4171915a06e20a9c3e50fd504e61f287cb03820d6c1fa8640806b0fd43e584410c81006600c80dd0a960a34000401981ba00d400c4075850220ba01ac2810069006606e8281003100d63d88762803313542a5803507ce0ab43d881bb0032334c2434019816211c40e08491027228f45258a4d0032054c0f480750416173c2e18170806b06ac01a405b883616645e0403589aa079406e848508d20a0401a82790ff900d60f280dd090a11a414081bb016200d4001805b0082178201ac1e50162121423384691a920dac0218035001d07960f281ab84f606aa0f2c4d51c1a037436d827903be0a040f246db99a602bc70680dd06d601142f08281037517862a583e30bc11826044868284cf14a466c86350be2099a2f0c1c10922293449681a11479176e1458289187114ae13d852a86e715841b943cf883a20cc3d28cda81bb0374046827b0a960f3c295c41d0b3a23fa1e7ce13011a1ec41e781230a5634ac2dcc3550c110f3e0778e1301ba023413d81ab06920fd42ed41ab89aa148c2f0850d12c903760d587290de6037470987b1031e02342a583f5042a16a40f083ce8a570a1c3b140dd81de06ac295821b01b914ae077808d035624441db852f0a9a18d42f8852b09aa345416b84850a0e26bc4b6452b81de06ac48883b710ae1cd20fdc3c90ef106ae2ce81aa8107020c0f341ab835602342a585a90246085467c81fb079f09743df41ab835616e41fa8e1301de0f3c2958d630c8116e628d81ab07ea03bc2a987890c6906ae2ce8419011a06ac13c84d91392143424041ab8356290c70981ab0a96354c12e89168357384c04680ef0a9609740d58cd30b72282a0d5c08d0a9609740d5810b031e1efa0d5c62119ba06ac15e43cf8e460f3c3a744098812179a1c2c57903cd0ac668a877683cb079415881bc84cf099c2688c87070a1b6a367c4d10d9d1f5e0cf8b0c8fa31f4447447d598ae2b9a3e8cba10fa11f1e1b38cdc86fb0a7c1be45a38c86168a3e0c84d108a078a264cae1130206544cc43458992267a00dcb3b16922b245a28b51162a281c54681eb068a) (ReplayFast.packedGroup 6 0xe2c123849a80471354291895f03c6008c46a40759a3e09e410a825d0c8601d202fc0470f3e148c1d780ef093a0bcc03384d5088e16f41b289d71b8a017c69e8d1e80bf15f407784d5011a098414e829713522b345ad85cf16a635b432e813300ee0d1c5558b3307da07b402f404780ce011c1b2836f021e02321b7c36b1356011e1b3800100b20ebc033836f0d0e011c07783e30ef5011e1b38059075e03bc24e8001088a1a1c26a8b890832257c2fd843302ee055c02382b709e9011e26a8059083217ec23f84f1008d1a1e01788ca888b0d9c000808d075e03bc24e806706de11144a685d586ca0dac0e5827e888b15e42228d0a86df03bc1d9836f08b5111626a85231a6110ce51a8480875f0d9c3cd825a8333066448a419793f627fc0cb891880cf019c26a814510e210cc4348c4f09e9019e1d7899b0d0e13541d78067086a1752033c44510e2019c27a43af875e1cca343c68709aa37c2343c97b18c90ebe1d78617086625b21d7c08d075e135443a844510e613d22eac89119c9100e26e875e875f10d414e8c3e86df106420183af0baa0dba33bc1510e49196e13f894c8caf37545cf457f801215fa25fc259097d12362468aac8c932ae43ac464580e6226a320c2590f7d093e12782be897f173c25f875a8c531f4c529461786a63032309ca1b091e283a014c1270052325207ac14501e9184667c821e8c13052c67a45fd8306173a2fdc51308f60e82041ccb1010517be66b898713aa00cc41d45eb8a0e18722dbc0ef0b6d17861028b82834312a446185e10bd6272c0d08b068bd7069c0d189788bc32d0c4d081a515e912fe6b984be888709bc41741e1888610ea02bc1e105e6015a2eec8831059173e2e78aba812b02c405680950735176e4ce81788b9f173c4be85dd148a035c58a83310bb6010a2eec5cf12fa176c43745cf806e23440a080370b9d176e042897d157601842e7c8d101aa18e452245c5909621242bd45c395ca2bdc007449384c2124a2dac53f07c5160e097868489ef0a1c695835518ed13060d981e2879b106c13d85a9079a11521e7cd51079a0f3c260817c879f0f3c0bc44ef8ce6029438e40db81b61ae2255c42718fe234a231c5130a2a0282207c4d7162d0f0e00288c8826f0fa421d407380e61b1a03cc3e51a5a0f82008c007001600342b1855f0ac201e41e1840f0fea17ac401801105462fc429c882f18661fe4156898b003a2fa40df88fb040a21cc4668807026e242c1a38594881f15a45fc890703150f0e2af856317de00fa0dac1b501690e46232853f1bc22fac035820305fe365a0f7c5470a46158c0f7822311a90e1e1e18d2d0fa50bee0ba8173001d0a9e12b854104c1092e2138582844b089412589bd033a2602125c1a703362c82112cb3f1332067c585421f8256049c048878c843b1b040a787a10e25061e077803d8b4a151c01e4041806600b427b403d878a00f416b85530c6a1864639403d808209f426b803d083a14946ac83a0808301040b786ba808311c40bc81710a96098457d403d8a9600f413e827b04c211c40bc8afb159a1e840a786c10f8e30f4255403d815202ac2d2852508e2152c0c38391081e08741308041007a08946e3882f1a8d01062a584710b4a061c1c8821d04c21494055841d11da0894277817d0b8602ac10f8040843b02ac10e84e509c616d20c3c5a5083a11c42a5824b0736143c0c3817113be05e20c3c41d07360de428780ab0a4a098423181870f91092e05480ab0b4a1494238854b071a0a9c10e8261007a08944f2800f05f611c41c685a5054e152c10e8261015600f40548525070e33743ba824b095500f601e8c52843b08740b842a78a4a169405580a9071a103c238854b09ca138c2da82a6881f158c20742a784c213842728471054e101c60b80ab083a149401d880b09de170e4d48afb03422cf2153c0a901562c3c0078187054e35922dac17102f21154027878e837302d40dc45a583ca0232230c7e103061da2205c5a5061a0c6c4b143b5876a109c205837111a6118432b865b0be2184c2fd8cba8757219c17f41438756201a04cc143013114de031806105411326701815c887f1a4c38443a9817e031400180610075036e29b80db087e065426483a9127110fe4b983a9126d036e57081a1033629ba066c43f01b616d406680d7126916d606d8aa7123d14de29b83a914e229f449e45a5959e0c544b0459989e216922c8c6df1b79153e5d68abe81072134041804281ff17fc07f88ef080106de0db8101177114de2648aee828f1a1c0a481470ef914be42d8ca70b1914ae1e183e50d1e2b22113c2271799118e28484628a53042c23f451f89b211a40b98484888b1fb42dd84448a07151c6928e13030a00cc6cd450186ee15842928d5f1bbd03ce21080f30e85130e13b8312898330945dd44978fb60b3a24ac6df067d01d60f181e702b201d2231c5130a2e17ba16cc2d90e510dd62148374885b04fc477440f84460e1a033c06700d213aa204c5051b15101e0068d8c87cf27345b482870dad0f3e0ec853683cb152c1db821503ca07ea1dbc47106b705e40b842699902298430b421d9a5605e20fdc4bb0de614bc0e0c0e302d6153c31a8619133d06a61d0802f01d3192405640e38382133c0718d63043a1cb2071c0e301d20d6c26787350abe039c39a85450352))) (q (ReplayFast.packedGroup 6 0xfc1cd8305002602ce5d28bce807f0fdc1a58da70739004e00980b308320d9c0118d57065d004e05984190a4209ec4e68013005204e44a78616802702cc27f80ab00260f9c143803e8027008c13d852106ce15740598419139a04fc27f80a917ae377408b80ab06ca0e8c5f1887101ea313410088bf002502ce082841b17c615742dc827b06ce037c29084ff10c6368415a8ddd109e00a40488c9f016606ec06d41058aba22e41b388b30209065e0588b1f113a24bc5948a468027256400981970332244c0cf89f6833306940cc45d594b62a5c0648ad68b73248c22d43a7900e20141d386648b1f02c42c4c84d043d15f642688e301da049a01bc0bb006e251227fcbe304f6106c3a58749109a033227bcbe30c8d02e605d80b900ba2af4559886f019213be0bc8a17147a02ec02e445588aa05e21d1c62119ba0e8a260c8fd0951126e0bc8a6b104e327a105c1e70416077224bc8fd0bf9120e6a88c9e800f000c003833b0fc91156426802508a9035e5f18813042a16a406b884d0d7111b624b82fe885319e4077846d084e10a42688856885310a4374446d81de08d4375444d8256213418b44458a7a2f7a21ac20f09d213d2217c3bf0899104e077899e881700ec5958bee87831d9413f43b1812a0e8a1d7ca41179d0e46162838b8f3e13540118d1b04c50bd617a848286df14b42a68d850c79016e205805a869b17ac23f4339965a136464f87b7090903de03480f6861711b460c4037806e1bfa0b3c51502cd0a962a382a4815f1494057423184fa08c207bc06b01ed0bde1d9830a85eb0e445f484d9101e17ba162c4d51a4a384c4ea82c5072107260e485b909e90aee388876c84c722b42ff8143103213dc15540d79a9e2df409140d191fa256c4c180d701a224842f6893884b70a7c5ac425389aa1b84000424784ea083c260423b8a46347211bc5410aad05ee40984d51a4a275419082c50722261a0a1c279042a207a09ac951061a254a099c42f026a050c29e86510265050e0a18b69085e0d9c1f18861178a2cd209ac42f08260d3c1aa8134828705ec0a1842f082614241fc87db1b7905ee5b48817085e104c0a185090a7a15142c483f91b620d341a7811908120cec11b802302f508de284834d189d05ee4bd842f11b207dc10084d702f619020a1cb8306aa1784099c133027a30e2099cb8306aa0ec203ac26104a5019e53681fb19d1016e56a8ad1061e25a201fca05139a10d4454805a80470d9c0118dd90826135403b83f9007e115c1b5813313d2322c03a8067020904ce215825a820b02c4066406780ea008c20984d500ee37641fc845713d201145cb839c807f13540118077007e104c2918ce30ac2267403a83f90f3a000c53580670f8500fe011841309aa01dc03a8523020a376c1b58dd507f227a43ce81db08ae2e1c001803f0199041626a80750046148c2ea86ac80eb1354011841300ea04141b380010a822f3c0bf84570cad041629184d500ea008c356827b01ba0d9c1b28001180601dc39b845714bd01de1bb8c6280eb135401187650a461ab413d80dd0bbe104c2178365021e098a033c4570089017e1e081cb0119008e033802300ea259403b82f5020a017c20c8988820b332c29f88891a11017e26a805f06ce38344eb8105028608dc03b83af00ce04cc11d892b062a1e5211dc48f0c2628b40678920820b0d9c02f810502872efc61d410580ee0ebc033814300ee091c17b83670046017c26a807508660414706896504762272123c3670046017c26a8075086638344b284ef0477106c6378176846f135403a843300be008c1d783670a4612740998ac1062e2efc05f8c790a8208ea0f6c0bf019901de26a80750866017c01183af06ce01dc24e8105038e04cc56a89bd01aa2962082c4d50a46332c409853f07ae061446a82390bdd01de03a802312ca017c1b38077199614fc444818480ef008c1b3806702662b0408281ed08b6106c03b41ed86ce13540e383af1002148c69880750a460d9c26a8023075e071c40081331582318c08281ed0aaa146411b84d500ea10cc291836700460ebc0e3880102662b04082805f03da155417687bd04e618720f6c3af158e03544d1413380be0d9c03388f916e504161d7802309aa0d9c0e3880100ea017c5608929146629446318bbf020a02fc19c41058a46150411b851880eb017c01183670a0e163c2ac8bbf17fe01d203bc4ef096e227203ac05f0046163c1b3846715fa119427f847b08d20ebc033831700ea01dc49584d5034a067c4eb8a3880ef24a419c8a3280eb0ebc232836709fe01d403b89630192250203bc0d5020901d61b383af0046017c23d858f08ce2bf418b807501aa032c0d28a6480eb13541b383af004611a4232805f0b1e119c57e831700ea123c24580770192275c4ad407792962f1c49c407580460d9c283805f0b1e148c286851511aa2efc23284d5113a177c619889680bf1354291802308fe141c2ac8bcf0a1a11640f884d50a46008c2438d2508fe141c2ac836b179e1434698805f09ea0d9430e870b18ed017e0e982bb1935008e0118732808f0c5452b402380b2011c26a8523075e03bc24e82f300ea09846ea80230d3e13c46a3402380b2148c1d780ef093a011c179864306ca135403a808d00be05d41b3806709ea31dc6928547004615e422d818507c6) (q (ReplayFast.packedGroup 6 0x144c234810b18ae064c6758679020215e40ed8bb9021a208401f815306b21d4421186a882a7008c33c83c502a50b86063846a83b71b542db879680ff220403f8ba7090d07362cc80c7039a008c02284d503b6121c48e84e712ca11a440788af05d210742e18489199a155c5cc8061010a07a422241db818e148c0ed82e91a1e0c8a0edc4d50a5107360638bcf09aa37d42af81cd105a0e4c1ca847f090e11a44eb8599199a22e42ab8cb10f25073602285b304fd044618a830d1361031e2a180450a8a02342838d2d0046135440784810606031c2a1853d0eb6151412c8d4f091a173c2c280f983da0732063c5071a5a150c26a880f06061204219847f0a7a01142a2808d0eb6169c05b800f02ae09646de87a7091902de08883c0808b02dc17180450a0e034c06340e181c236f453588a681a7135419040c789aa011428384810a8a008c05b82e30a7a0ba40bb8a6b05a617fc06383c307ca09740694045816e076c26a82d305c2148c17c841501c210dc6718dbd114e03e45e5804510c2223427a42f9850e148c26a80b705d2076c147828d05220be41b082d31ada0c8c4b28c570c8e118a1b0c08505220a342af8399072e301c0f8808a85f303dc03641db85c6135468780770ed60a345f280bf8c0609744fc40b789aa0b4c29180bf082a0ddc59a8ce303b614d405b4193805e0c8a05fc2f909ce1354692828d052226ac5e58085090e11fc0c984690c5a29ac05f87928647157c6ef42f99a42141c2c68023051e2eb42e840af88ca0be469685bd08ca0be402c854701ce008c26a8d250e5a0f144078433030a02bc24c8df3087612745bc8b5b0472181a190ccb10c42121217cc5bd00460d2408b86370a360be4266859285f3045c01183490e5a18d42f88d7505f10bf6130809285f32a943a08d1505ae335a102c1170c6a146c2f3414182f2038a04dc3610b1616ba049c4651a420b7c1738b0f0a8e148c23281410616384c191880b191e11f434b809b012627e20a0c2fd0a8e148c23283211c260c8c40582df05ce2c3c647893319aa187c17c82051aca05043e7416982d605a431a811683b30764454439f968e1dfc5a6439b8a3e20ba16cc2d90e350ce60a28ce0865f14f467084e117290c162788a4885e30db455f8d9282a30f7c0a842dd8026156a144c3d7002507fe3cf84d50cba07fc10784f4835f1c143a386f70d7e06bc3d942838046157c29284190bb509be0bf82a7118d09165dd80b0833709140cd81a7164909163eb8b40841b0f84314420b94da039c03341ed88c2108c15d41d183061bea0e6cb5b091e2d2a0ddc4d718c209320dac261017302c434780b8826304c458f875a834b0ce45f4419980021a0a08bc0e7022d05a630c841282930a0c1428b588257008c20f4117878a154a082c0230e59036e08280db0e6904160828171037e11c40bc41058e1a0f4439640f5889611242eb40db81de1cb4642870d051a079206cc2890f1d035e14886b081a330d40f340cd99d605f205dc72d0cf6052433840b994da28ba02ec55f083e196a01fc0e70eb612dc392403799d205bc2484013902600dc45980b900ba00dc42684550b52004c01f80f517c60ea41b4886f09de02ec2ba8577019a12c4095889c819b02ec2bb8575006e02e41b48be3002600fc07a884d08aa16a41d4886f09de04ac67440bb97c600dc05c805d19ca0da401d8005031e004c01f80f5109a11542d483a910de13bc2908327017612c46748139087610fc41c40bb97c600dc009803f01ea213405c84550b520ea443784ef19ca148444e8139087603642ea40b9806e135405c405d802603d45f180370752017405d8a98817331ac41583690ca9017601b8455002603d401b884d17c616a402e8b04814f2dbc58e819f137100de01f803709aa2f3c6358507086634840538e0d071605da053cbe30aba004c01b84d518d62f3c07a8647019a126c10a86cd048a06740d380d0806f00fc01b82f10f6e2f8c0f64037807e004c5f180a7006e354464f80cc806f2f8c00980a7020a071c4568191007e1e6406b80db043200dc05c410597c6004c053803f0c9e368406640a7817e0314005864f0bfd00fe40980a7007e041468089ef015616845f188fd1a0e004c0da80a7007e041468089ef015609ec2d08be311fa341c2878bd506f2142420e874b0afa06040e681d101b60d7c105403780ba1b041df8036820b029c01f841d04f615745f18bcf1a1e142c283853f08120d2c082884d0c420b742d888fd0f92102c1378168820b2f8c0538bcf0a7e130401f841d04f62f3c28285211161029e01f841d04f6029c6ab839b08fa10245e740a7807e05e45e7850513bd00fe053803f109a32c401288450562284c31883b11a1e0e7201fc0a7007e2f8c5e78505020a045c6a881ec822f00fc68780a7179e1414082839d0aea2f8c158811714d607b208bcbcf0a7e004c5f1879f04c504161e18631073218b423e8da8814f029c01fcce5007e08345f18117073e180c082411797c6030c01f820d19ca04160098be30e5a1d0c1df8a97017619b40a48ad6814f3394009803f041a2f8c5f280a7020a1cb43a183bf164504164098d52814f2f9401f84f7020a0e9c2ae8521179e343c29f80a6820b2f9435c801301eb0efc39640b38d820524699403f802600fc20a80b2817302e453b403f9aae) (ReplayFast.packedGroup 6 0xc84045407d844613642198dc1090209d42b1852305f6023c13880f1013e025c048807d0336085c3fb81e2811f13640e4848080bf1e7c0ea879f192e13642198dc10f3e07ba024c4d9007612043cf804903aa2fb44448092809300ec26c84331ad209d43cf804900be03ec0fe8b5880bf012401d80231a5a050a024c03b1b82012403a8d691ac2017a03ac3630a7e204c60f84a680bf136413a8dc105be10cc01a801b1bda04a40788baf03660d8c011807500c20a5402f8259070e01e43804075806a0bf415440498076370416f84d90866120400d8275009204a46f680f103922eba024c03b1b820b7c69684d9086635a400d879f006a008c02487910dea0c1c6058247055203ec063808e80930a4c14a8b588077006c01a802300921e4401d876f00ea000c089407580360124011803b0ede1194034806b04ea145426c8c5701e22ebc0e48b590f8500ee6b4801b006a01243c880bf00ca148c6ed806b08ca141c28a851304ea158c3cf84d9057e03f413080751b0236640018baf0076072448b40fd88ca141c01184d9179e04c463483931c1e05d40e480fc8263008c158841e81fb019401d8507179e148c232851300d60afc011803508ce31a4181839301fa0d54262869b0b92067c18a8b1a81fb1c7c0a38966817f09d428a84650a0e144c3cf8035004613642d3840101fa34140948c6900e9012628a84650a0e158c2918cf10091023e63b8061052a017c0c781308093119400d8c770a0e00d426c84f5042e07d40e5805f0c3a12fa00dc2750f3e00d401184d90a4606fc21a82971bb602340f581550a0e119c232818f0f5a1e8c0c9829b0bf22d6443483030102079c0f1847b05f6322400d869d0b3e1a0412c8a0903da173a00dc023083e0124090808f017e09841f2801a8327008c0c941eb82aa136428381db086e1194233851301ba0a6c45b88690e4203f417d826c83b70cb427a4155852e136421a879f031637040aa84e113b1055626c8297086a1e7c0c580350b3e05520e8c70d0c1219d20e6cd4f02ab09640468154836b1d6c3af85310e5a1a0438b84030b01066e21589f88327051421e41558b9e07443ad41438a46107c6ed4035806a34ac1aa814306d203620a1c03505021e7c4178142806b00d41c88154806b00d426c8d1f1a560d5463b84651452275412e4083842a09e426c80dd03fa020c094836916b21e7c695837f049a0a2c14283c70335020e68f80dd09b209e433080230326095411f808301621c9a0cdc03510d622dc200834f18ed064e12e866109b217bc1c54035850e00d2091c1eb0b2900d62de80350046148c54784d90abe2f543c0828d0246064c0b98262832716a43fb839a806b0a3c1488b59050e00d40a1c02309b2050a091c2150b46048a01ac82f17e600d20c1c6c509a2152c2db80230e5a0d24206867f007e094a0a9c69d007d04ae5d1895c82331a741998c68822704a46348000818f09d42b1812b12ad02fe666802b0716095a056c59f04b1029e15986f080930ecc67282590226173a015c02b007e008c024853d179e0cac6b34049817e02b41b1802b0b7a0c040318049018e008c01f811901de1d6c3e980a70916123c593898309e2066a08cc7d31829044e3ad82bb03061d9a056c03f015a008c3e983dd022603bc392411380560124063803f022502b62de8063007e008c1848d670fa60f7412e80ad16ad044e5f385aa815b03bc25b875a80bb1eb40368a0109f900ae2de84d5090e2fa423f850706be012401f80230232135423f8507007e02b4011815300c61eb429184870a26064c5358c57005606d402e82990092031c14d8b59022506d605a832917bd054e26a848708fe29ac62b802b0a46144c2838193050e054c13d8aa082a7054c26a8487004611fc2838a6b18ae00ac291851303261eb402480c70225054e26a847f0a0e1eb425140ad8b7a13542438be908fe141c1af8a6b18ae00ac291851303261eb402480c7007e008c05681390232128c089c087022619ca08cc30902a102b626a847f0a0e1eb460180630159012626a8be508fe141c2af8523090e11fc2898048816f2e8c5e74063807e008c14e806304b631a2031c0bf053e15143d6829d00da021426a8333051a00fc0318be904a20ccc14680630a8a008c281852f007e1f4c1a4847b058619da031c4d5053a04340118333007e1f4c1a4848712ca016416b8cef1bca018c3e688c5016d043669784f48217008c01f8349078a0b0a063c4d50ea616f44eb40bf804600fc1f040b79afe179c31a81170e7d02b62cf808d004600fc0568537016a06d2056c08d007e13540118c9b09ea1934500813d07fa105c0da4063807e008c1ee87d300c603bc68540638046135401f8c630b7a02b40318d2f09ea22dc39b81b4815b326c5cc403f89aa031c170803f0b3a13d42748d2d0a2a144c64181cd008a157c2918a6b195e064c02482611b02173201fc1cd008a1354011880f1b7a00fc20a83770b4e0ffc1f28377082a31341a5839d016e0464056403f85c213540118b99010a13d427084db018e157c291803f12ca144c0d0403f89aa0b840118b99010a020403080c7039a01142af8523149e00fc174847b0d460c8c13b838f18ea09fc14b80be807f135417084f509c2293c53581cd008a031c011854f1732021404080610f5a203c17f852308fe)))) (q (q (ReplayFast.packedGroup 6 0x146c0418349022e18d40318c4a8107189403f407180e2151403fc045011901c629e873280a3145c04e822d197d0116022803500a1019e0778183150e1ad2028c02b008b0a441ad828d00ce0114028828701ee0a3c036804f002e15d403887f080a30a3402883c501de149c0f280450a9a18cc2fb872d0df238743a24071851e03dc5f982131355005e13d81bd002d0146033828d06b60a4402282870c56014407b89aa80a3019c1ad8291008a0a1c66880510836157c27d81d902e1019e0338071050e0114395828d03ca1a8407783c50a9a1cb431a86010cfa30ac383406780e203bc022872b078a0a340f286a101c60a0c0f2854b00ce153431a85f115461cea038c287051e150c071835b17e609e426b82151bae035a02fc55f02ca0d02022c28d03ca1cbc022805900be09ec20b80dd038a03bc3b28c9f0182113202fc0450266152c1f0804500be02c4099854b00e230b41064071808a01c402f80b101ce297202fc04500e204cc041805e80eb19d4052872880e304cc10d405f81de0d2411a8490808b105411d8044807710541bb8be901c1003e007802b0112008c01d83630b5d00ee03a8d1b0c8e017c04580751a3602240bd8013001e00ac35b8325056200ec42284d51236008c10884eb032e1cb4213873480bf022c03a803b001e02240098d1b02f600ac35b8bcb025a2fa419282b114d6327c42284d5123601fc011834907660844291813903722ef419d812109d6039439687430b2e0fd44b3805f0ba62c7c2e381af029a1cf426f807107e5022e1b1808989aa008c01d807500260adc15c85591c46141c204839308fd01de44f880a80eb01dc01d800f09aa01d40fa87530a06335c70982e702ed01d603b800f09aa02242818cd708ca01d2044c00f09aa00ec01581f719361bbc086407789aa0d3401d800f0b76008c12b855d0656021a02fc9bb15a62a5201dc03b00ab004c46e403b801e00ac26a84f506aa00ec1958d2518ed00ee02a800f0a0600ea02ac17b0077003c01584d509ea0d540118090801f01dc2838559006a0224011810500aa095c08c8df300ee143404484b3007613540ff827d001e13c40f1811f0092141c5e78ba30f3e11944eb898512ce25ac06a89c6801f01dc2328507179e13640448049006a156412b803b04fa008c007805f07be0c9408c834907661e7c4eb810501e62c7c22987148113008c01a80770a1a141c5e7805f00aa107c01d84d9105a022410781d3090e0cac2ff8c690541022603b8507179e13645d1879f08ca275c27a895d09b601dc011805f0692141c5e783b3020a00d404484ab0d210226011805f00ee141c5e783df06d20d8c01a855904ae0a7c2f4405f80ee14342838bcf17461e7c26c846513ae00d40118b2d00be085c05d895c80bf017c02a80770a2a148c283850d0092125401a855904ae2cb4158802309b22e641b682f103a603f44a6405f80ee1434596805500760ac401185ff020600d42838bcf174607fc3cf84d908ca275c24387f7072e077410b84f105e202244ac887d0d221374346405589b2037402a8077007607fc6e584f10a0e083c28980350092017c2c68da280ab01dc28685070a2a144c291857900aa16441fc407781161364240807703a637042b68035011e024c21980230a4615046348519101e2c3a049c4f506aa008c162859f012322b4275408f804614241d7408b9b8200d44ca40779b82008c049808b09b200d46e0803b0122024c04780770c3a0cac44540778ac210cc011852300ee31b45df82ed0f7a14f407f408f81260244011841f006a023c01d8c750545023e0478093812213642408dc1006a203c6878093081220b45e785590a2235bc1cb825705f608fc05040939b820e4c5e780351115024626c84331b821e7c5f28091101e0ac43e48b2d083a23e42d68bb50cca03243424091804600d46e0808f04ae15741958e22811f008c6e0808b8a8231a41958bce801f119c3cf84d905f6003c020848680fb008c01a872d01de0f140e8407980f2008c02e8035066601f203cc035004601e40da407d84c214aa03cc05d009200d426c82610a8e02bc6708e131a4a008c04981850002126440582a50171017601a803b054600d40248ce1039a017202fc7211b3a100202ec0350076096404680490f3e008c70985bf0eb6063c289850708ce173c151882106be04f439080f880930514024802311dd01262de803b03fe015426c8145009216fc0ef85070f5a21a2024c14500aa31d426c843500922d6450c4049828a008c02e804906a610f2024c05518ea157c02480350a460fc428c85450a7a073202ec4d9007607fc02a81e3042e0514283805c80ab00ec01184d90af209f40ff80550b7e121c289850700be1fdc0ee84f103b5017e1a98bc503c1015601184d903a6026c27a4049809216f426c850b116e076a024c4d90a2a10cc6e080350046148c48682430092015412b826108de2c3c4078c6880ab14542858559004601e404540498a2a142c2888098807700ec00d802309b2243421d80490252000c3b28055048e1742024c03b0046006c2f1403b806a136401d84811b82012402f807d030a142c29f85471836096425284e30dce104203ec03500fa012400d86f50f22008c1b6407d809200ec6e084d90036158c0118523044601f440782c90596328c124824107ba) (q (ReplayFast.packedGroup 6 0x81204ac41907aa06c404a8aec81ef040426981fb022e18d428d80f6820307ec0738471078a0cdc080859b0cc504063c588e881f311c40a040f79222179a06cc8930c7e179470086ba81930c3418a897f033a265a03bc53d050e03da037c53d0abe332c1978ce109c2080411e80e5020a28941ae80f8809f078c2218120802f005c2b4827b042a079c42680170ad209ec10a81df183a1fe445d87f4802f013c2b585610ac6213400b404f901615ac2b08563037e0ab400b82b91112160c02781cf0ff201bc608890b10e6201c4328595068e200a029c03500a621343e3874880a701dc20d8215022a01ec02987f9009e304443989cd07de242203dc3db002501de20d827b01be0f34064807b04aa03640eb80771059036613d841b00f60a2409680df01b21fe424e81a30fe5036620d811480f7106c13d80df079a032402781bf055a097410a8bd101b20d0c08a8685025e1fe43fa807b0245032620d8b631016075c064400980122f8206ac4d70219020e0418ce507ae02c422b81f30abe13b409a8ccd0202095a041c1350105011e18b805b02220c6c06a8046826b0a7c29e865319c9020e29e8ce508ae07cc1aa808302aa1872088c15d02220fb409a4111822226ea0aec9ad061a26da0aac9ab01021d22041cccd19ca115c0f983550ca21164041855f09da0dac416810300da0a6c13f414d801e0baa0a3c00f02f1020e67284570a7a07cc1aa808306d60df430e41458aea0e1202fc15304a5005600a805e809700540254143802a2b0a09dc01511ad015e00a8056827300540d04131802a093a096c015079d04a600a8c44823f0054264411b802a0eaa08cc015044d045600a899c82270054356410d802a10c2082c0150969040e00a81f08203005415a40ff802a207207ec01505e503ee00a82ae81f3005445240f3802a127a078c015110d039600a85c081c300546bc40d7802a177a069c0151b75032600a8ba8818f00540b140c1802a33fa05fc015116102f600a82ca814b00540ae40a1802a15ea04fc0150a31019e28e856680bb2ad454e83ed1561013611c89ea807f18e4060837b0741009638d839f00330d442364001811a013400c8025009a152c02e80ef0032012438d802307a6146c3b9854d0c6a18ec311872d030600043b884ad00cd00060008199046619b200cc04d0a96028401f800109aa008c0ad801908ca384c692843314d63724618815713b213942718deb06da01844868861020234a200cc04d09aa203c2a580a1007e0004011871b003202340778303014a027c215850708f6140417b8abf08520d6204fc04d09aa028401f808d014a203c18180ef004611fc069849d1732005415c89fd013e0e4c5ab40a5843222d2050c04d0a96017204fc04d0e360ecc050809e809b169437c80a5009902e61bb841501c617cc0d440a583ca1cba050ccb100b1027e33787d906220c744d1409d802a376a04dc079007d0136117808c804b3494709803517cd0056063804d0a4615cc2b78015004a05e460081590f810056050804d0662026c00a80a3013a02f4290852514da1f4c0268521109a1d241304015813a013400a85230ae614842b788a100e621340f3409b809a15c42b985250b1e15bc00a8573013e079c04e85230a42026a050c09d009a00542b885230ae61484292856f196233e430881e714da02fc04d409d8a4a012426d809d0842029405c81f9014229fa05cc0bd0a42039c12e40a5814a01342b885730a4a32c430880e2814b029405080bf078a211a052c3310099027604e80a18a4a01342b885730b11027e426804c813b027c02680a1017e0cc4193809d014a241448083a511ed029629285230a42082a04ec5710a4615cc29085250ade211c2e284bb0139028604f804d010a0d541b6409f809a15c45d1845a809b02e402680a10a461494175871b014a027a026c5210a4a242402640c7802a15bc27a404d8a4a0d9c29080c70142005402681a711b5031e3e98900817f149405840bd809a1484292890911c902e62908525121102862908525009a242440a404d8a4214940d587d2802b028402685230a42290c40d80ef002a05e403987fe81431494026852305d60282052c31d063223d2050c04d0e361484292833507c6027e479831b120102763d587b4809b013404e80ef11d5027629082b904c1013602685210ae2148c2b98525002a05e404e8073013e1ffc412858f043e29b441e409f90ee148412e85710ae6149406a809f107a04ec05e8244809b1484291804d002a01ca026c0150a4605e4026821116b1027e291852501aa033c41b848310a50276291852102f2191204dc073107902661bb8d5c812f09e400985211a61024e2b28cab04d228fc32c81950c2a117a048c3c50451023e1de836e81132bcc52189768107004c290855f09ae09e469840498106012403f81170c6a0d2408a404980920224045c07f00fa018a044c07f022e18d402480830692146c04580490106023c39683c90111023e02280ef01061ce438783c50c11022e26585e681130114077872d00e319f43048712809301fc047808900b205cc038829d052e012441788cf053e21a4045408f853e022414e8071011e08c40328808811f022413e829709ae0a74038855f17e6022c00a8d51080e10c4264838102fa2834133408b89ae09f408d88088113) (ReplayFast.packedGroup 6 0x1461f4810680970ffc3954047882e1caa020c4150e5500ee2b0872a805f025c01a402b800a0102014c5770aea00a200dc01b1746004a00dc8b30662237200ac541016d001e00d80150a8a00d45e78d1b001e00ec14e806f009e00ac0178bf302f232bc003874d025500be017801b002a151401a8559007607a2022c05b0e3500be00d80150a8a02dc01a40078036005401a85450076135c00780070abe09f434e840f023e2b72015c4cf0a3a006c00a80351a36001c395804f0e5a10145ed870c80431c3c03386bc800f006c0158045004213c40034021802a003c03180dd0041001e00d8015005615142af806f00f210541bb8437005e277c3f28007009635aa017c01b002a1514015893f005e011426d837700de157c0428138808b006c0158377002a1514017829d00de157c0ed84d709aa24fc0228085026212a2022c01b002a15142c6802f00c20a74305402f8a8a10dc1be402b80360054015800f00c6037402c402b803600542a2843700360054037804f06fa0ccc042871b038e0bac0a8401b852e006c03788fc80370a6c14c8b59050e00ac01d809d09ae013c5cc8081028a05ac4f981ad04ea034427a84db010a006c38d806f0abe161c01a826b0aa2011c0178044808f2844078404580b61d3403f83448077166401a402b8b66013c05a8b590e3601bc024802b00760004257804508e9005601a853d0ab2095c02880350a7a013c03e864700ee0054148843d0b1a011c27682d2808f004c3958d6d1746004c29e855700de15442ac858d01161c6c2af8047072a020a045c55f0726020e276810280fb00d43c080830025014601a853d00a210dc1b489ab0b3d014601a853d05ba01bc01a853d00a210dc007807d011623f40bc8a4881172f2c64e407d887201f2041c04f07bd017e05280cc80a300d429e806f0abe017c028813b0605017e01a805f042a167a02fc03506d2017c0dd82790b3d01460278051006a003c38d82f105d602140a8407f81920892028c0350a7a003c037869d06ee105421c80fb05aa0fec028831e80fb00d429e804f1205017e01a853d030220bc0ac861d0a7a10dc02f89aa80df138403e806f06720a3c5ac828d050e150c670855f059a0d4c15e8b9502362894072406f89c201f450a85f500fa0ce40bc806f00fe2d6410081c280ff01bc38d8ccb008a00040bc84bd15f501be2a18ce109c201fc0378259047a2e5203fc333015901f64428ce0809f020c01a402f839e05f4017804e80f30dec08c407389ae278a038c53917de0db202fc0810b510006000875680b3000403c404980021d6a022c00100e500f60008a6c807700045ee403580021cca010c0010135005e1bb872a8003008400080af009201140108017083a0dcc00080210092005c01e872d070601142a5872b080a00d40388204802f00040228281008a008401a80170042016401d8048802f011401080350e56000408b8635002e146c1fa8d7a802f1cac00081170c662e2c01e8017011e022c08b86370a36134445e872c800301140108035004201242a5805f0042012402c807d002e00f4000803b0e5619e404683c508a21cd2000c07d00420124000805905c6011400b854b04e601fc2bf8b351abe15245cd818c80ff011413980210092000402c82e309aa34840ad816700fd01f6010804919520002024c021008a00d403e8049007a0d2407780991126273c31a85d90d9e097c3654099807a005c37283490b6d023e0228035004102363b986dd0dc501f6022804902920002024c045004200d408b8635007a0d2428d89e0808b0084022804900fa0fd2045c66b0cce373c334407f94d6141c23485fb0a0215e40db40498042152c024805f0e5101c602f8c86809300f41c1854b01de124a022c08d0a9600f40108045040a017c1a44045811a00f46b18204807b008c010401780fe151414e81610e5a005c02481530115005e024803d078a011407780170d3a01c201ec10b0043005c397401f966a1caa00bc01703f605a407140178042007c06a80b9007a135c06b801701de1e1c04c808e81ab00f4010801f01aa005c386408f8f0a1e0c0474017802e277a06ac021003e02e401e870d0cc21c0c39581fb022e18d430087350cea11041ba40b981de008400f869d0a5a070201ec03d055a03bc010801f078a02e439a872d0d3a074205cc021003e00f439a84cf02661a7422085b6807b0f1401e84cf08961cb201ec0ef112618d430c8021003e133c4cf816b01c609f426b811306ce00f4395871b07d61cc2010c5a502d2007c071827d0172135c2a580d501fa0984405884d00422edc0f340d581aa012439587350e521cb41e4845081ab007c071827d01a902e60b48170803f0edc00f409587f21caa048cd390e55007e07c801f0b4a045c3198b8b01b2024407480b88123025400fc09108e21b0c02481870706169408b86330bee039c06c86270bb21864398847310aa1aec00f80db02da09945e483c5021e13e411082c108420eb416d409181221c0a074c0db0a361b24545872d01ea179a06cc635022e169205cc0db0da50256386873506ce1c6c25c80d88123024405a80f88123024407b809506ee11c40718d5f017203a451140958e5602540fd81170c6a146c32f8a8b1af5025607b81fb01ce045c31a84d30c3211c4071816b08f20b5c04a80b90882))) (q (ReplayFast.packedGroup 6 0x32ec05189f880df0124396842700dd013e039804e80df01bc00384970eb901be00386fc807b012400388ad0bfe00f202dcba30059013e47e85ce809300b45d1802d006e012405889f8809300b45d1802d006e016c02480d7010a23f42794049809e0122032c1a5019900d611c80f2804301bc0324015802a00d2001c003004101de001821c80e7000c0534071800602ea037c003054d01b60018d2e80d731bc01a406982fe00d2032ccfd0069018e01a80030c39017629d803480b70f6c01a4059979e00d202bc5410069015629f803480a70f6401a404b80061c32024c003054500f600182a8806f0f5c01a40338c0a00d2018cc7900690046034806500d60d4c008402d8aba00d2015c62119ba007a007c035000600ac0038719005a1cb40078759077e052c206851d19e500ae009802b005a1cb46b1804909ba1cc2016c08b006900ae01a800f000600d40098ccb10260ecc1eb82571ac61cb405d8dd1002a326401c87fa802700d411b803507b21574004c257000700d40018ccb00261cc42a084970de5000e01a800300f61cb40048729000e1cd421383710692095421786f28027156401a4003806a00240a680350026002401580b107be000c01c802d1746249a016c0350072004c0188255001200ac05883df00062e8c4988077125222ac17a802c806300d4004802b0162004c1ef800300722e8c492402b806a002400983df04f6106c0158b63006202fa015c0350012004c1ef841b04f6037c12a874b005600cc36882d9001e1cba019c035001e00b603c872e805700d4004814c803300d42d880810bb9002601a801900260f640158008803300d400c8255018a00d400983d9051217fa015c621072e009600083168033002401b801919a600d400c801300120e4c13c802b105a075c15e4019804a0062015c0350012004c1ec86211015009601a801300120e4c13c800f09ae085403980e10055006601a80090002003c01a8179006e0a2457d80b31599004641a801a801300d40098ba3006a004c1ec8d1b006e0a2400885070a7a14fc2aa8d1f003215d4020839508fe191c09b81790012295432484250d8100660198024802300d400983d9002200dc2bc8d1b00a6006402282790512003c0bc80b3000b00143d44011806a004c025838905120f6401b8d1b002200f400e802d109e0d442038087149100b601a8d1b0026012c14483d9071200dc008803d008a015401a801307b20a2400e8575006e01941aa8b99094a34ac1038147006602cc016808880ab00d402580131a360e2414483d9006e004401e85ff018a021c01a8013072a1e4a026c34f00b5012e01a801307b200dc1448d1b002220b4025805508da014c022803500260f6401b846d1a360a2400e88ad01c213b40bc80b3009a129401987a880ab00d40098d1b05120f6401b801100d60d441aa8045009a129400e80e1006605e4059802d12ed014e06186030741013601a81910182144c6ca404b806a346c003804a800b0014037807712e5012e01a801307b20a2403840118abe00ec6b78011026e01643174037806a004c1ec82890bfe00da01ec0c7192d00de01a82890ede00d40038d1b00260f6414488ad055500ce04680348063037c405402f999600d2016cb0101062bfa013c0550069008e4098034803b003c01a401b802e018a004c96f14e6032c51d4005955e25c40678a748007000c00280090036007426b802e803b000c002802319d201e401b817919d20bac16c8afe8037000c00280090046000c002803d003633a403c849c801301ec01e40038146106c13d812500a61d24004813f003a000c02b8d87187e08042544003827e2f5c00188a8803b084420d827b11320492004c41b014609ec09280530e9222a40018009181202fa004c41b01461d240298d8706ca0dac4e6827b024a04f40368201149100161448034800300d40078035000214fc0bf8005004e10740048ccb0aae1dbc6da830b009a05f4352801d15b60bbc07580bc803b31bc2078c21010d00266da8027000a00b420e8001003a192c4f285cb0011007601a802d000214fc5f284a1094e080c0c580c702be055c278801c805b343c01a4027806a000429f8557006a000429f817f000e2f3c6878393178a009c025842d00c5009e01a80010a7e05fc01385ff1422356a013c035000214fc0bf85ff006a000429f817f000e04dc5f28bc50c5e36d46658005004e0bbc0a1804d0179009e01a80010a7e05fc0038137179e2f945e2862f1b6a0e5c68787f7000a009c06287bb013e08ac03f402781a60bba002c035000214fc0bf82d700060b940198027006200b42ff88ad000e332c5e78db511de343c1c98bc500c6001468d804d011e356c317807d013e117404a809d00b9025622e893b00ba077410380790d561acc125868a80bb0b1c3618d3300ba11dc3a6408f8006023a002c035000214fc0bf82e5179e36d44568033000a062c18284a4811f225c3b7805080ff356c33a807d921e01fc084406380820252024c06309550006047804900fa023c02482e309620002047c08f011b01f4046408f8656155c009888a811b01e4007875481170a24137408587c616d42ac4083861e1c6a03fc3150e3500e601c871a80fb12dc38d4079897a1c6a03bc30d0e3501be18d871a80c70eec38d405b87d20cf202cc3e9067d) (q (ReplayFast.packedGroup 4 0x12c0df820902de05e4006807900720222006c001009601741a480670e59002e01d802e800b01d4000c00f0002009c01b876e8003001c00980010012015c034872c800300240028001088e015c459800b0d0a01141a881290086021c4ae400b888e01c2000c005088e18840008071007225a2002c011009a009c018844700220014682800b004a0c4c2ff80ec801702a400b4005888e17fc223841d0022009c01881370c5e006413e8577001600340908adb008a00fc189851308fe05e4002400d888e10740088027006204dc3178019072e0e340558639023a003200cc0190141003600480270062002c0228011088e04dc317841d00ae049c13e801d01fe0012005c009004e00c420e8447002204dc455884f001a002c1bc82d1059e005c014862f10620194016818900da292200bc5ff00a1004622385e30036004400f80171285007e0488d050056009400f40178036204400480911a0a00ac00b80410076009c2238057072e011400e805f13be001603b8004805b00d40164043847200b201ec05700130024016400f801e19d2010c021005900c667c8bfd0086337403084c2805b00c4323802c805f011c035402d805e013c01e802d00a6012402d84970e79016e01680530ec10126024805b007a01bc396802d00a60d241e5860f0be2) (ReplayFast.packedGroup 3 0x801d0e5d00060038735000a1cc4000800300f2003c26e85310096000c03c809280070024000800d00160014025803306921cb400180670d8a13741da400b804200f402c800d0a660ecc000804b0e5a053c1a484d71b22004400584230c1a1abc227401180021ca46678674801b001c39a40058002001c28e804b00460ecc267800d000a01741a4872d029e00440098001000e1d040258e250772108c0058682802700040028023099e0174396834907661474263401180021cb41a483570d9100160068079002200e435d800100aa018c00a849d01fa02c40028930802300041a48079001f0b6430d400d88e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23036 : (runProg 6 (evenMask 217) (s23036,get4 s23036 0) p23036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h90 h95 h102 h104 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4788 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s23036 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5976,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6978,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,Z2347,Z3735⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6308 u80 80),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u95 Z1580 95),Z7223,(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R Z2608 u116 116),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R Z647 u69 69),(R Z6694 u116 116),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1814 u67 67),(R Z7550 u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z2952 121),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6811,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2131 u107 107),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z5598 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6032,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1254 57),Z7060,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2401,Z3787⟩,⟨⟨Z436,Z6386,Z436,Z436⟩,⟨(R u95 Z1600 95),(R Z7299 u80 80),(R u95 Z1600 95),(R u95 Z1600 95)⟩,(R Z2660 u116 116),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R Z699 u80 80),Z6735,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1846,(R Z7616 u116 116),Z1846,Z1846⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5357 u26 26) u90 90)⟩,⟨⟨(R u20 Z982 20),Z6838,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2187,Z3372,Z5680⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6120,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u95 Z1374 95),(R Z7093 u116 116),(R u95 Z1374 95),(R u95 Z1374 95)⟩,Z2451,Z3866⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6444 u116 116),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1666 1),(R (R Z7421 u80 80) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u53 Z2723 53),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z6757,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7728 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z3048 121),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨Z1077,(R Z6872 u116 116),Z1077,Z1077⟩,(R u43 Z2250 43),Z3472,(R (R Z5733 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6212,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7171,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u57 (R u53 Z2512 53) 57),Z4922⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z6532,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1746,Z7494,Z1746,Z1746⟩,(R u120 Z2856 120),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z6785 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2023 71),(R Z7801 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨Z1125,Z6898,Z1125,Z1125⟩,(R (R Z2291 u76 76) u107 107),Z3616,Z5830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5990 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1193 20),(R Z6998 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u62 Z2358 62),Z3754⟩,⟨⟨Z387,(R Z6336 u80 80),Z387,Z387⟩,⟨(R u95 Z1584 95),Z7244,(R u95 Z1584 95),(R u95 Z1584 95)⟩,Z2613,(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z652,(R Z6710 u116 116),Z652,Z652⟩,⟨Z1818,(R Z7578 u28 28),Z1818,Z1818⟩,(R u121 Z2956 121),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨Z961,Z6817,Z961,Z961⟩,Z2163,(R u95 Z3256 95),Z5610⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6044 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1279 121),(R Z7066 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u43 Z2413 43),Z3805⟩,⟨⟨Z473,Z6400,Z473,Z473⟩,⟨(R u95 Z1604 95),(R Z7359 u28 28),(R u95 Z1604 95),(R u95 Z1604 95)⟩,(R Z2664 u116 116),Z5034⟩,⟨⟨Z703,Z6741,Z703,Z703⟩,⟨Z1853,(R Z7630 u116 116),Z1853,Z1853⟩,(R u57 Z3019 57),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z6846 u28 28) u116 116),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u43 Z2198 43),Z3382,Z5691⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6162 u116 116),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u95 Z1379 95),(R Z7105 u116 116),(R u95 Z1379 95),(R u95 Z1379 95)⟩,Z2455,Z3875⟩,⟨⟨(R u12 Z547 12),(R Z6456 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1694 65),(R (R Z7449 u28 28) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u12 Z771 12),(R Z6762 u116 116),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u7 Z1993 7),(R Z7750 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3069 u107 107),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨Z1103,Z6882,Z1103,Z1103⟩,Z2254,Z3512,(R (R Z5745 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6232,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z7195 u80 80),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,(R u121 Z2542 121),Z4932⟩,⟨⟨(R Z621 u5 5),(R Z6560 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1758,(R Z7502 u28 28),Z1758,Z1758⟩,(R u120 Z2860 120),Z5285⟩,⟨⟨Z859,(R (R Z6791 u80 80) u116 116),Z859,Z859⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z7817 u116 116),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u126 Z3197 126),Z5486⟩,⟨⟨(R u7 Z1132 7),Z6919,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2295,Z3632,Z5841⟩⟩⟩,⟨⟨⟨⟨Z35,Z6004,Z35,Z35⟩,⟨(R u120 Z1217 120),Z7042,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2370 u38 38),Z3760⟩,⟨⟨(R u65 Z418 65),Z6350,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1589 95),(R (R Z7255 u28 28) u116 116),(R u95 Z1589 95),(R u95 Z1589 95)⟩,Z2632,Z4990⟩,⟨⟨Z657,(R Z6716 u80 80),Z657,Z657⟩,⟨Z1826,(R Z7586 u116 116),Z1826,Z1826⟩,(R u121 Z2960 121),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6822,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2171,Z3318,(R (R Z5655 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6092,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z7074 u80 80),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2431,Z3854⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6412 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z7405 u80 80),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R u20 Z2670 20),Z5041⟩,⟨⟨(R u7 Z710 7),(R Z6746 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1862 104),(R Z7648 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u57 Z3029 57),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z1044 u5 5),Z6860,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u43 Z2213 43),Z3415,(R (R Z5710 u38 38) u102 102)⟩⟩,⟨⟨⟨Z290,(R Z6176 u80 80),Z290,Z290⟩,⟨(R u95 Z1386 95),(R Z7130 u28 28),(R u95 Z1386 95),(R u95 Z1386 95)⟩,(R (R Z2478 u40 40) u64 64),Z3879⟩,⟨⟨(R u12 Z553 12),(R Z6486 u116 116),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1701 65),(R (R Z7466 u80 80) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 (R u53 Z2781 53) 62),Z5230⟩,⟨⟨Z782,Z6771,Z782,Z782⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7755 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨Z1112,Z6887,Z1112,Z1112⟩,(R u12 Z2261 12),Z3550,Z5769⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6272,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1498,Z7204,Z1498,Z1498⟩,Z2560,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z631,Z6602,Z631,Z631⟩,⟨(R Z1763 u102 102),Z7518,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R Z889 u26 26),Z6798,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7830 u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 Z3205 126),Z5498⟩,⟨⟨(R u7 Z1148 7),(R Z6933 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2322,Z3708,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6020,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1228 120),Z7050,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u126 Z2386 126),Z3776⟩,⟨⟨(R u65 Z427 65),Z6360,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1594 95),(R Z7288 u116 116),(R u95 Z1594 95),(R u95 Z1594 95)⟩,Z2655,Z4997⟩,⟨⟨Z684,(R Z6729 u116 116),Z684,Z684⟩,⟨Z1833,(R Z7596 u28 28),Z1833,Z1833⟩,(R u121 Z2964 121),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R u20 Z974 20),Z6832,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2180,Z3333,Z5665⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z6108,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1369,Z7082,Z1369,Z1369⟩,Z2443,Z3861⟩,⟨⟨Z493,Z6428,Z493,Z493⟩,⟨(R u95 Z1637 95),(R Z7412 u80 80),(R u95 Z1637 95),(R u95 Z1637 95)⟩,Z2680,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u7 Z723 7),Z6751,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z7685 u116 116),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u57 Z3033 57),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6865,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u43 (R u12 Z2246 12) 43),Z3443,(R (R Z5716 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6188,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7156 u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u104 Z2491 104),Z3883⟩,⟨⟨(R u12 Z561 12),Z6512,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1726,(R (R Z7484 u80 80) u116 116),Z1726,Z1726⟩,(R u126 Z2816 126),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z6779 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z7765 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨Z1119,(R Z6891 u28 28),Z1119,Z1119⟩,Z2282,Z3591,Z5817⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6296 u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1541 126),(R Z7213 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2586,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z638,Z6650,Z638,Z638⟩,⟨(R Z1788 u3 3),(R Z7527 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u57 Z2947 57),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6805,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z7849 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3209 126),(R (R Z5536 u38 38) u102 102)⟩,⟨⟨(R u71 Z1165 71),Z6955,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2342,Z3718,Z5968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5980,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),Z6988,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2348,Z3737⟩,⟨⟨(R u71 Z366 71),(R (R Z6310 u28 28) u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 Z1581 95),(R Z7225 u116 116),(R u95 Z1581 95),(R u95 Z1581 95)⟩,(R Z2610 u116 116),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R Z649 u69 69),Z6700,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7561,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 Z2953 121),(R (R (R (R Z5329 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z926 20),Z6814,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2136,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z5600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6036,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1274 121),Z7061,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u43 Z2402 43),Z3789⟩,⟨⟨Z440,(R Z6394 u116 116),Z440,Z440⟩,⟨(R u95 Z1601 95),(R Z7300 u80 80),(R u95 Z1601 95),(R u95 Z1601 95)⟩,(R Z2661 u116 116),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R Z700 u80 80),Z6737,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1848,Z7627,Z1848,Z1848⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R u20 Z983 20),(R Z6841 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2188,Z3373,Z5682⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z6130 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1375,Z7096,Z1375,Z1375⟩,(R Z2452 u107 107),Z3868⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z6446,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R Z7440 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u53 Z2729 53),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R u71 Z749 71),Z6758,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1977,(R Z7732 u116 116),Z1977,Z1977⟩,(R u121 Z3055 121),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z1079,Z6878,Z1079,Z1079⟩,(R u43 (R u12 Z2251 12) 43),Z3491,(R (R Z5736 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6220,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,Z7184,Z1447,Z1447⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z6544 u28 28),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1752,Z7497,Z1752,Z1752⟩,(R u120 Z2857 120),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u65 Z853 65),(R Z6786 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z7806 u116 116),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨Z1126,(R Z6899 u116 116),Z1126,Z1126⟩,(R (R Z2292 u76 76) u107 107),Z3618,Z5831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5992 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1206 u56 56),(R (R Z6999 u28 28) u116 116),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 Z2360 62),Z3756⟩,⟨⟨(R u1 Z392 1),(R (R Z6344 u80 80) u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1585 95),(R Z7246 u116 116),(R u95 Z1585 95),(R u95 Z1585 95)⟩,Z2619,Z4985⟩,⟨⟨Z653,(R Z6712 u116 116),Z653,Z653⟩,⟨Z1820,Z7581,Z1820,Z1820⟩,(R u121 Z2957 121),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6818,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2164,(R u95 Z3257 95),Z5636⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6052,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1280 121),(R Z7068 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2425,Z3806⟩,⟨⟨Z484,Z6402,Z484,Z484⟩,⟨(R u95 Z1605 95),(R (R Z7360 u28 28) u116 116),(R u95 Z1605 95),(R u95 Z1605 95)⟩,Z2665,Z5036⟩,⟨⟨(R Z704 u80 80),Z6742,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u104 Z1855 104),Z7631,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u57 Z3020 57),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z6856,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,(R u43 Z2207 43),Z3386,Z5693⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6164 u116 116),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1381,Z7114,Z1381,Z1381⟩,Z2458,Z3876⟩,⟨⟨(R u12 Z548 12),Z6468,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1695 65),(R (R Z7450 u28 28) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u53 Z2744 53) u61 61),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨Z774,Z6763,Z774,Z774⟩,⟨(R u7 Z1995 7),(R Z7751 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071,(R (R Z5396 u26 26) u90 90)⟩,⟨⟨Z1105,(R Z6883 u116 116),Z1105,Z1105⟩,(R u12 Z2255 12),Z3517,(R (R Z5746 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6236 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 Z1484 95),(R Z7198 u80 80),(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u121 Z2547 121),Z4936⟩,⟨⟨Z626,(R (R Z6562 u28 28) u116 116),Z626,Z626⟩,⟨(R Z1759 u102 102),Z7508,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2877 u117 117),Z5291⟩,⟨⟨Z864,Z6793,Z864,Z864⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z7821 u116 116),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u126 Z3198 126),Z5489⟩,⟨⟨(R u7 Z1135 7),Z6924,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2297,Z3649,Z5842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6008,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1222,(R Z7043 u28 28),Z1222,Z1222⟩,(R u126 Z2377 126),Z3762⟩,⟨⟨(R u65 Z421 65),Z6352,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1590 95),(R Z7270 u116 116),(R u95 Z1590 95),(R u95 Z1590 95)⟩,Z2635,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z663,Z6717,Z663,Z663⟩,⟨Z1827,(R Z7590 u28 28),Z1827,Z1827⟩,(R u121 Z2961 121),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R Z969 u67 67),(R Z6827 u116 116),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2173,Z3319,(R (R Z5656 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6094 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z7075 u80 80),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2435,Z3858⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6422,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7407 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2674,Z5046⟩,⟨⟨(R u7 Z714 7),Z6748,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1868 u116 116),(R (R Z7650 u28 28) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 (R u43 Z3030 43) 57),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1051,(R Z6861 u116 116),Z1051,Z1051⟩,Z2242,Z3434,(R (R Z5711 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6178,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1391,(R Z7133 u28 28),Z1391,Z1391⟩,(R (R Z2480 u40 40) u64 64),Z3880⟩,⟨⟨(R u12 Z555 12),Z6492,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1703 65),(R Z7471 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2790 62),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u1 Z817 1),Z6772,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z7757 u28 28) u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨Z1113,Z6888,Z1113,Z1113⟩,(R u12 Z2262 12),Z3572,Z5772⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6284,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1530 126),(R Z7205 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2581,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z632,Z6614,Z632,Z632⟩,⟨(R Z1764 u102 102),(R Z7520 u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u120 (R u104 Z2920 104) 120),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z897,Z6799,Z897,Z897⟩,⟨(R u57 Z2089 57),Z7831,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3206 126),Z5502⟩,⟨⟨(R u71 Z1158 71),(R Z6938 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2326,Z3710,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6022 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1229 u84 84),(R Z7051 u116 116),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u126 Z2390 126),Z3778⟩,⟨⟨(R u65 Z428 65),(R Z6362 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1595 95),Z7291,(R u95 Z1595 95),(R u95 Z1595 95)⟩,Z2657,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z687,Z6731,Z687,Z687⟩,⟨Z1834,Z7605,Z1834,Z1834⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z976 20),Z6835,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2183,Z3337,Z5666⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6112 u80 80),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1370,(R Z7085 u28 28),Z1370,Z1370⟩,(R Z2448 u107 107),Z3862⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z6436,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1643,(R (R Z7413 u28 28) u80 80),Z1643,Z1643⟩,(R u20 Z2681 20),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u71 Z742 71),Z6752,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),(R Z7693 u28 28),(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,(R u57 (R u43 Z3034 43) 57),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6866,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u43 Z2247 43),Z3469,(R (R Z5725 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6192,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7167,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R (R Z2503 u80 80) u128 128),Z3885⟩,⟨⟨(R u12 Z564 12),Z6518,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1734 u38 38),(R (R Z7486 u80 80) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2825,(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u65 Z845 65),(R Z6780 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),(R (R Z7766 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3120 u128 128),(R (R Z5410 u26 26) u90 90)⟩,⟨⟨Z1121,Z6893,Z1121,Z1121⟩,Z2285,Z3613,Z5818⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6300 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1542 126),Z7215,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2596,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z641,Z6652,Z641,Z641⟩,⟨Z1794,(R (R Z7529 u28 28) u116 116),Z1794,Z1794⟩,(R u121 Z2949 121),(R (R Z5325 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z6807,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2119 121),(R Z7852 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z5537 u38 38) u102 102)⟩,⟨⟨(R u71 Z1167 71),(R Z6957 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2344,Z3719,(R Z5969 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5984,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z6990 u116 116),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R u62 Z2351 62),Z3739⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z6312 u28 28) u80 80),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u95 Z1582 95),Z7234,(R u95 Z1582 95),(R u95 Z1582 95)⟩,Z2611,Z4971⟩,⟨⟨(R Z650 u69 69),(R Z6702 u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7562 u116 116),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z2954 121),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),Z6815,(R Z943 u3 3),(R Z943 u3 3)⟩,Z2157,Z3254,(R (R Z5601 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6040,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),Z7064,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2404,Z3801⟩,⟨⟨(R u12 Z453 12),(R Z6396 u116 116),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u95 Z1602 95),(R Z7355 u28 28),(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R Z2662 u116 116),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R Z701 u80 80),(R Z6738 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u104 Z1849 104),(R Z7628 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R u20 Z986 20),(R Z6844 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u43 Z2194 43),Z3376,Z5686⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z6132 u28 28),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1376,(R Z7097 u28 28),Z1376,Z1376⟩,(R Z2453 u107 107),Z3873⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z6448,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1689 65),(R (R Z7442 u80 80) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2735 53),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z6760,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u7 Z1990 7),(R Z7744 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3057 121),(R (R Z5391 u26 26) u90 90)⟩,⟨⟨Z1082,(R Z6879 u116 116),Z1082,Z1082⟩,(R u43 (R u12 Z2252 12) 43),Z3501,(R (R Z5738 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z7188 u80 80),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u121 Z2535 121),Z4929⟩,⟨⟨Z599,(R Z6554 u28 28),Z599,Z599⟩,⟨Z1753,(R Z7499 u116 116),Z1753,Z1753⟩,(R u120 Z2858 120),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z6789 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7813 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R u62 Z3191 62),Z5468⟩,⟨⟨Z1127,Z6900,Z1127,Z1127⟩,(R (R Z2293 u76 76) u107 107),Z3619,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5998,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,(R Z7038 u80 80),Z1210,Z1210⟩,(R u62 Z2364 62),Z3758⟩,⟨⟨(R u1 Z398 1),(R Z6346 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1586 95),(R Z7253 u28 28),(R u95 Z1586 95),(R u95 Z1586 95)⟩,Z2620,Z4986⟩,⟨⟨Z654,Z6713,Z654,Z654⟩,⟨Z1821,Z7584,Z1821,Z1821⟩,(R u121 Z2958 121),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6819 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2166,(R Z3258 u128 128),Z5637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1282 u90 90),(R Z7069 u80 80),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2429,Z3823⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6404,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1606,(R Z7398 u80 80),Z1606,Z1606⟩,Z2668,Z5037⟩,⟨⟨Z705,Z6744,Z705,Z705⟩,⟨(R u104 Z1857 104),(R Z7632 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 (R u43 Z3021 43) 57),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1023,Z6857,Z1023,Z1023⟩,(R u43 Z2210 43),Z3388,Z5700⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6168,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u95 Z1384 95),Z7124,(R u95 Z1384 95),(R u95 Z1384 95)⟩,(R (R Z2475 u40 40) u64 64),Z3877⟩,⟨⟨(R u12 Z550 12),Z6472,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1698 65),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2772,Z5223⟩,⟨⟨(R u12 Z776 12),(R Z6764 u80 80),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u7 Z1996 7),(R (R Z7752 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3092 u64 64),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z1106,Z6884,Z1106,Z1106⟩,(R u12 Z2258 12),Z3546,Z5766⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6248,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u95 Z1485 95),(R (R Z7200 u80 80) u116 116),(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R u121 Z2548 121),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z628,(R (R Z6564 u28 28) u116 116),Z628,Z628⟩,⟨(R Z1760 u102 102),(R Z7512 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u120 (R u104 Z2907 104) 120),Z5292⟩,⟨⟨Z871,Z6795,Z871,Z871⟩,⟨(R u104 (R Z2078 u102 102) 104),Z7827,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u126 Z3199 126),Z5492⟩,⟨⟨(R u7 Z1141 7),Z6925,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2310,Z3651,Z5845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6014,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1223 120),Z7046,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u126 Z2380 126),Z3763⟩,⟨⟨(R u65 Z422 65),Z6354,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1591 95),Z7275,(R u95 Z1591 95),(R u95 Z1591 95)⟩,Z2637,Z4994⟩,⟨⟨Z665,Z6718,Z665,Z665⟩,⟨Z1828,(R Z7593 u28 28),Z1828,Z1828⟩,(R u121 Z2962 121),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),(R Z6829 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2175,Z3326,(R (R Z5658 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,Z6100,Z87,Z87⟩,⟨(R Z1365 u28 28),(R Z7078 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2437,Z3859⟩,⟨⟨(R Z491 u90 90),Z6424,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1633 95),(R Z7408 u80 80),(R u95 Z1633 95),(R u95 Z1633 95)⟩,(R u20 Z2675 20),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z6749 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R Z7665 u116 116),Z1871,Z1871⟩,(R u57 Z3031 57),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1054,Z6862,Z1054,Z1054⟩,(R u43 Z2243 43),Z3437,(R (R Z5712 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6180,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1427,(R Z7134 u28 28),Z1427,Z1427⟩,(R u104 Z2482 104),Z3881⟩,⟨⟨(R u12 Z557 12),(R Z6496 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1704 65),(R (R Z7472 u80 80) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),Z6775,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7763 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3107,(R (R Z5403 u26 26) u90 90)⟩,⟨⟨Z1114,Z6889,Z1114,Z1114⟩,Z2279,Z3579,Z5777⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6292,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1535 126),Z7207,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2582,(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z635,(R Z6622 u116 116),Z635,Z635⟩,⟨Z1765,Z7521,Z1765,Z1765⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨Z909,Z6802,Z909,Z909⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7832 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u126 Z3207 126),Z5527⟩,⟨⟨(R u71 Z1161 71),(R Z6939 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2330,Z3713,Z5960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6024 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z7054,Z1235,Z1235⟩,(R u126 Z2393 126),Z3780⟩,⟨⟨(R u65 Z430 65),Z6378,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1597 95),(R Z7293 u80 80),(R u95 Z1597 95),(R u95 Z1597 95)⟩,Z2658,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨Z695,Z6732,Z695,Z695⟩,⟨Z1838,Z7614,Z1838,Z1838⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5353 u26 26) u90 90)⟩,⟨⟨(R u20 Z977 20),Z6836,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2185,Z3339,Z5667⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6114,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u95 Z1372 95),Z7091,(R u95 Z1372 95),(R u95 Z1372 95)⟩,(R Z2449 u107 107),Z3863⟩,⟨⟨Z531,Z6440,Z531,Z531⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z7419 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u20 Z2682 20),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z6753,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R Z7695 u28 28) u116 116),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,(R u121 Z3045 121),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z6867 u116 116),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u43 Z2248 43),Z3470,(R (R Z5730 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6194 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7168 u116 116),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2507,Z3886⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z6524,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1740,Z7490,Z1740,Z1740⟩,(R u53 Z2836 53),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z6782 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R (R Z7768 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3123 u116 116) u128 128),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨Z1123,Z6894,Z1123,Z1123⟩,(R Z2289 u107 107),Z3614,Z5821⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z6302 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),Z7216,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2605,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z644,(R Z6666 u116 116),Z644,Z644⟩,⟨Z1797,(R Z7530 u28 28),Z1797,Z1797⟩,(R u121 Z2950 121),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6808 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u121 Z2126 121),Z3211,Z5591⟩,⟨⟨(R u95 (R u71 Z1169 71) 95),Z6960,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,Z2345,Z3722,(R Z5972 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5988,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z6997 u28 28),Z1182,Z1182⟩,(R u62 Z2354 62),Z3742⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z6326 u80 80),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u95 Z1583 95),Z7241,(R u95 Z1583 95),(R u95 Z1583 95)⟩,(R Z2612 u116 116),Z4979⟩,⟨⟨(R Z651 u69 69),Z6708,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7566 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u121 Z2955 121),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨Z958,(R Z6816 u116 116),Z958,Z958⟩,Z2159,(R u95 Z3255 95),(R (R Z5607 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6042 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1277 121),Z7065,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u43 Z2407 43),Z3803⟩,⟨⟨(R Z465 u26 26),Z6398,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u95 Z1603 95),(R Z7358 u28 28),(R u95 Z1603 95),(R u95 Z1603 95)⟩,(R Z2663 u116 116),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R Z702 u80 80),Z6740,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u104 Z1851 104),Z7629,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3018,(R (R Z5362 u26 26) u90 90)⟩,⟨⟨(R u20 Z989 20),(R Z6845 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u43 Z2196 43),Z3378,Z5688⟩⟩,⟨⟨⟨Z247,Z6154,Z247,Z247⟩,⟨(R u95 Z1378 95),Z7104,(R u95 Z1378 95),(R u95 Z1378 95)⟩,Z2454,Z3874⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6452,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z7446 u28 28) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R u12 Z770 12),Z6761,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u7 Z1992 7),(R (R Z7746 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨Z1088,(R Z6881 u116 116),Z1088,Z1088⟩,Z2253,Z3505,(R (R Z5742 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6228 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z7192 u28 28) u80 80),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u121 Z2541 121),Z4930⟩,⟨⟨Z609,(R Z6556 u28 28),Z609,Z609⟩,⟨Z1754,Z7500,Z1754,Z1754⟩,(R u120 Z2859 120),Z5270⟩,⟨⟨(R u65 Z856 65),(R Z6790 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z7815 u116 116),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z5471⟩,⟨⟨Z1128,Z6918,Z1128,Z1128⟩,(R Z2294 u76 76),Z3620,Z5838⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6000,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u120 Z1212 120),Z7040,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u62 Z2367 62),Z3759⟩,⟨⟨(R u65 Z415 65),(R Z6348 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1588 95),(R Z7254 u28 28),(R u95 Z1588 95),(R u95 Z1588 95)⟩,Z2623,Z4989⟩,⟨⟨Z656,Z6715,Z656,Z656⟩,⟨Z1822,Z7585,Z1822,Z1822⟩,(R u121 Z2959 121),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6821,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2167,Z3317,(R (R Z5653 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6060,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R (R Z7072 u28 28) u80 80),Z1341,Z1341⟩,Z2430,Z3830⟩,⟨⟨(R Z488 u76 76),Z6408,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z7403 u80 80),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,Z2669,Z5040⟩,⟨⟨(R u7 Z707 7),Z6745,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1859,Z7639,Z1859,Z1859⟩,(R u57 Z3022 57),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u53 Z1032 53),Z6859,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u43 Z2212 43),Z3390,(R (R Z5709 u38 38) u102 102)⟩⟩,⟨⟨⟨Z287,Z6172,Z287,Z287⟩,⟨(R u95 Z1385 95),(R Z7126 u116 116),(R u95 Z1385 95),(R u95 Z1385 95)⟩,(R Z2477 u64 64),Z3878⟩,⟨⟨(R u12 Z551 12),Z6484,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1700 65),(R Z7461 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z5224 u38 38) u102 102)⟩,⟨⟨(R u12 Z777 12),(R Z6769 u28 28),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7753 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z1108,(R Z6886 u80 80),Z1108,Z1108⟩,Z2259,Z3547,Z5768⟩⟩,⟨⟨⟨Z334,Z6252,Z334,Z334⟩,⟨(R u95 Z1487 95),Z7202,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R Z2556 u117 117),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z629,(R Z6568 u28 28),Z629,Z629⟩,⟨(R Z1761 u102 102),Z7515,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u120 Z2908 120),Z5297⟩,⟨⟨(R u20 Z877 20),(R Z6796 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2083,(R Z7828 u116 116),Z2083,Z2083⟩,(R u126 Z3204 126),Z5494⟩,⟨⟨(R u7 Z1145 7),(R Z6932 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2318 u61 61),Z3663,Z5846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1224 120),Z7049,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u126 Z2384 126),Z3775⟩,⟨⟨(R u65 Z424 65),Z6356,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1592 95),Z7287,(R u95 Z1592 95),(R u95 Z1592 95)⟩,Z2652,Z4995⟩,⟨⟨Z683,Z6720,Z683,Z683⟩,⟨Z1832,(R (R Z7595 u28 28) u116 116),Z1832,Z1832⟩,(R u121 Z2963 121),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),Z6831,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2177,Z3328,(R (R Z5661 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,Z6102,Z141,Z141⟩,⟨(R u95 Z1368 95),(R (R Z7080 u80 80) u116 116),(R u95 Z1368 95),(R u95 Z1368 95)⟩,Z2441,Z3860⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6426,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u95 Z1634 95),(R (R Z7409 u80 80) u116 116),(R u95 Z1634 95),(R u95 Z1634 95)⟩,(R u20 Z2676 20),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u7 Z720 7),Z6750,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z7671 u116 116),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6863,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u43 Z2245 43),Z3441,(R (R Z5715 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6184,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7145,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u104 Z2485 104),Z3882⟩,⟨⟨(R u12 Z559 12),Z6508,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1712,(R Z7483 u80 80),Z1712,Z1712⟩,(R u126 (R u120 Z2813 120) 126),Z5248⟩,⟨⟨(R u65 Z840 65),Z6776,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R (R Z7764 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3118 u116 116) u128 128),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨Z1118,Z6890,Z1118,Z1118⟩,Z2280,Z3589,Z5782⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6294 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1536 126),Z7211,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2585,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z637,(R Z6646 u116 116),Z637,Z637⟩,⟨(R u43 Z1773 43),(R Z7525 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u57 Z2933 57),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6804 u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z7840 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3208 126),(R (R Z5532 u38 38) u102 102)⟩,⟨⟨(R u95 (R u71 Z1163 71) 95),Z6946,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2334,Z3716,Z5964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6028,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),Z7055,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2396 u102 102),Z3782⟩,⟨⟨(R u65 Z431 65),Z6380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1598 95),(R Z7294 u80 80),(R u95 Z1598 95),(R u95 Z1598 95)⟩,Z2659,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z696,(R Z6733 u80 80),Z696,Z696⟩,⟨(R u104 Z1845 104),Z7615,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R u20 Z980 20),(R Z6837 u116 116),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2186,Z3341,Z5670⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6116,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u95 Z1373 95),Z7092,(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R Z2450 u107 107),Z3864⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6442 u116 116),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u1 Z1663 1),(R Z7420 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u20 Z2686 20),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z6754 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z7716 u116 116),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R u121 Z3046 121),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z1076,Z6868,Z1076,Z1076⟩,(R u43 (R u12 Z2249 12) 43),Z3471,(R (R Z5732 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6196 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7170 u116 116),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u57 Z2509 57),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z6528 u116 116),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1741,(R Z7491 u28 28),Z1741,Z1741⟩,(R u53 Z2840 53),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),(R (R Z6783 u28 28) u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2022 71),Z7799,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨Z1124,Z6897,Z1124,Z1124⟩,(R (R Z2290 u76 76) u107 107),Z3615,Z5827⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6304 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1547 u90 90),(R Z7217 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R Z2607 u116 116),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R Z646 u69 69),Z6672,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7544 u116 116),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u121 Z2951 121),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z6810,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u121 Z2128 121),(R (R Z3232 u61 61) u64 64),Z5593⟩,⟨⟨(R u71 Z1171 71),(R Z6969 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2346,Z3733,Z5974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23036 ok23036)
