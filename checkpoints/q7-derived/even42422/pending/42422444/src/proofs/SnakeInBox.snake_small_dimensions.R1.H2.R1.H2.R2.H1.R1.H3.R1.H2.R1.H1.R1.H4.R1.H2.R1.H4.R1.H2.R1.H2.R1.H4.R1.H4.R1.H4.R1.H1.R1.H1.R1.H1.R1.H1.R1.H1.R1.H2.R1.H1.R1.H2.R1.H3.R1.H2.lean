import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37269 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 8560081973902582349860) (lf 90117)) (node (lf 368677) (lf 900805692213133336) (lf 368677) (lf 368677)) (node (lf 1044953874296258756) (lf 9372062987713613070400) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076843046387410583718) (lf 8781695091172493295628) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479126669) (lf 85763786211339) (lf 972874287944171562) (lf 112710479126669)) (node (lf 97318390243469) (lf 1035951066443415576) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 8412697198885266473044) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983726) (lf 891813891221798932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677893651) (lf 11543863340) (lf 7453367415764194721854) (lf 1677893651)) (node (lf 105015911276699) (lf 9150638988642703196188) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 128657893703776) (lf 1794139) (lf 1794139)) (node (lf 140204243271870) (lf 7453250300183650320406) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521223348365) (lf 14228217940) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 112162668904506) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 828747003226963980) (lf 15101206689) (lf 15101206689)) (node (lf 3326251) (lf 8560172040397571784730) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3457381) (lf 972891879727824932) (lf 1335431)) (node (lf 6912598055) (lf 11543085080) (lf 6912598055) (lf 6912598055)) (node (lf 8043708269824413548682) (lf 9371927884122838220872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835915977) (lf 6125012668180596998164) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187975) (lf 119852807421963) (lf 891813893100847152) (lf 1187975)) (node (lf 7449600047) (lf 774704903586414620) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 128657088397396) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 7674737328758622568468) (lf 1859763) (lf 1859763))) (node (node (lf 2080579607) (lf 954868679756480523) (lf 8560226106682844512324) (lf 2080579607)) (node (lf 8523341855) (lf 9150503889449974857772) (lf 8523341855) (lf 8523341855)) (node (lf 999919527894007962) (lf 9372063010803357253738) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 972881983183503382) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 1138774) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167502018) (lf 119859250413626) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 972865489837752332) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7453232291282698944544) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 855785095410728998) (lf 4630618117)) (node (lf 860209) (lf 981894675969933336) (lf 860209) (lf 860209)) (node (lf 12249124496039062568972) (lf 116561923440716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407411962027) (lf 7453205263087864905748) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 774704907143184412) (lf 882809992917844030) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 105563585773596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 1053967664244621398) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 5903651740395191353366) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1026930675263766600) (lf 8560226109981379395658) (lf 1269787)) (node (lf 35738356162593) (lf 8412697176895033917484) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701911) (lf 122058139721822) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 8560289131788860375062) (lf 3293455) (lf 3293455))) (node (node (lf 87045020344130017658339344) (lf 1144034161448697946) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007486189767) (lf 8412634137495366893632) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474425541) (lf 972870987395973132) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 7453340377673756033056) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3375485) (lf 8191246172719034187814) (lf 1138699)) (node (lf 8633913990596238000266) (lf 14227767320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 9150621000632472748108) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 7010510426915794632724) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1204243) (lf 1008892087766876188) (lf 999907981276201030) (lf 1204243)) (node (lf 170432221659174) (lf 1026906483659030556) (lf 170432221659174) (lf 170432221659174)) (node (lf 14295802005) (lf 8634103167064992415834) (lf 14295802005) (lf 14295802005)) (node (lf 1007723) (lf 828752501456273430) (lf 1007723) (lf 1007723))) (node (node (lf 8043618172539877081226) (lf 13690830859) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644392003) (lf 9371999926323713490988) (lf 6644392003) (lf 6644392003)) (node (lf 9371954918371161129118) (lf 8191020978444014092300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375389) (lf 7231889373497756303386) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 15435874315) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 8486484164185122619456) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 7305766414088694906892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293521) (lf 6494001601647080685604) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155659) (lf 3244383) (lf 891813892295540772) (lf 155659)) (node (lf 125905692565667) (lf 981870486713761816) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829174317131) (lf 8634031099575349706824) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500755045) (lf 6124994653782087483412) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 102263909990424) (lf 936849888971980842) (lf 112711552966797)) (node (lf 95119165653132) (lf 1035953265466703896) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535523156041) (lf 9150566961834990714964) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372022478413690945710) (lf 999900282278887444) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677893637) (lf 954865381221548043) (lf 8560199081786545356862) (lf 1677893637)) (node (lf 104466155454618) (lf 7527136367765052981292) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765696389844703002698) (lf 9372063005305799114848) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162371) (lf 972874286601994262) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 119855827861590) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115943860034904068) (lf 8412670162993851039802) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6913040483) (lf 7674539165976971395084) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 8191264180520473935898) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1044953871812460580) (lf 1597579)) (node (lf 126455045701766) (lf 12482723864) (lf 126455045701766) (lf 126455045701766)) (node (lf 8634058124478159274122) (lf 8486529204579442917448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108541542600) (lf 7305604288900155785236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302667) (lf 123154631229464) (lf 999900284157935664) (lf 1302667)) (node (lf 16040468655) (lf 94568469331996) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322191048) (lf 139652204838996) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523817079) (lf 972888580119150612) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838659603) (lf 1035933476472012864) (lf 8781650085962545086532) (lf 5838659603)) (node (lf 140200686117051) (lf 8412670155297269645356) (lf 140200686117051) (lf 140200686117051)) (node (lf 1794205) (lf 675621316220600340) (lf 1794205) (lf 1794205)) (node (lf 3260681) (lf 8560172038198548529174) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 139647305891926) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 9371954898024021098554) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 6494001588452941152268) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 8560036935707285307424) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 936849888703545382) (lf 11074117765)) (node (lf 58827831877675) (lf 954875276826345496) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1144026463994560588) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857656139946) (lf 6125057704176870785044) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 401425) (lf 900805696441352220) (lf 118760007991358) (lf 401425)) (node (lf 105564995961004) (lf 109961632350236) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 1117019159478976598) (lf 1744981) (lf 1744981)) (node (lf 206716307161192) (lf 7453178242589612261398) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897477251082) (lf 1117002666804314123) (lf 999917878491463760) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 9150566939844758159404) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 5903624713299868942348) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 6272613645666841002010) (lf 3227925) (lf 3227925))) (node (node (lf 106113677910173) (lf 15033491552) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035937878814244998) (lf 9371864829330008408128) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 127558718603460) (lf 7453277316283856453644) (lf 127558718603460) (lf 127558718603460)) (node (lf 3162443) (lf 7453376406470775062560) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 3473789) (lf 8191264187117543702566) (lf 614411)) (node (lf 26941055131661) (lf 125351037157400) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 136353133035596) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 8191102047635353419796) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570256915) (lf 10470088732) (lf 118760813297738) (lf 5570256915)) (node (lf 16644571321) (lf 1144000075715493916) (lf 16644571321) (lf 16644571321)) (node (lf 12618104422856248672326) (lf 9371981937213971415130) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 25502367852) (lf 972867689532129302) (lf 25502367852) (lf 25502367852))) (node (node (lf 15944730714125) (lf 116554004594699) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 7527136375461634375738) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 6051207673089068548108) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 828759098794573850) (lf 3522845) (lf 3522845))) (node (node (lf 6644097059) (lf 15704612970) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 8412724209487914467392) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805726957799) (lf 7674728317161321299980) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 7453232293481722200100) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 9518817198302440800260) (lf 3375457) (lf 999900283352629284) (lf 9518817198302440800260)) (node (lf 1026915284114751620) (lf 1053928081825431576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1008916274136924232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 7010438369321756573716) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980775231620) (lf 112159514787864) (lf 7453340383171314171946) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 1053968763756265496) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395921) (lf 9150593983432754987092) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007715) (lf 8560145015501272629268) (lf 1007715) (lf 1007715))) (node (node (lf 83418980732527781374738436) (lf 981886979388424203) (lf 7674737355146901635140) (lf 83418980732527781374738436)) (node (lf 4362592315) (lf 8412616112101741101100) (lf 4362592315) (lf 4362592315)) (node (lf 14967070923) (lf 9371999957110039068772) (lf 14967070923) (lf 14967070923)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 123151745466379) (lf 4228128799) (lf 4228128799)) (node (lf 125907840344261) (lf 9371900854828492554298) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024035) (lf 6051252709085342334988) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 828752502127362080) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7453250308979743342630) (lf 7158066364012550996100)) (node (lf 319525) (lf 1008911876090232856) (lf 319525) (lf 319525)) (node (lf 44535388921869) (lf 128656283091016) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030211084363) (lf 8559982885914686996500) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433735) (lf 126453166161944) (lf 972886382974910512) (lf 1433735)) (node (lf 12819226791) (lf 8043618171436002656284) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 14630469718) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 972891878654083092) (lf 8523800679) (lf 8523800679))) (node (node (lf 86871553228934) (lf 1144019867529101376) (lf 972891882009526342) (lf 86871553228934)) (node (lf 140200551866527) (lf 9150539918246993887276) (lf 140200551866527) (lf 140200551866527)) (node (lf 1745101) (lf 101165808181280) (lf 1745101) (lf 1745101)) (node (lf 3244301) (lf 972888580253368342) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 1035947770123173978) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 136351925076026) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930430971941) (lf 7674593209172499939340) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506497) (lf 882806692772347936) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 1071957877524906022) (lf 13221798021)) (node (lf 102816082665643) (lf 13690830872) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432133) (lf 9150566957436944203852) (lf 14027432133) (lf 14027432133)) (node (lf 7315742821) (lf 7010501419716539875348) (lf 7315742821) (lf 7315742821))) (node (node (lf 5436219409) (lf 954848888546885643) (lf 891820490707484740) (lf 5436219409)) (node (lf 12550824099) (lf 8043735265026314502172) (lf 12550824099) (lf 12550824099)) (node (lf 186922681532436) (lf 16643981398) (lf 186922681532436) (lf 186922681532436)) (node (lf 136905775456441) (lf 7453205264187376533526) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407060603027) (lf 112155958018059) (lf 8781695128555888640080) (lf 120407060603027)) (node (lf 106115624272048) (lf 123156845821996) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195727) (lf 6493920523659648335884) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 7453205266386399789082) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454609) (lf 1144037459715145824) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 8634031095177303195712) (lf 44535120453701) (lf 44535120453701)) (node (lf 127558718357668) (lf 855785093665898508) (lf 127558718357668) (lf 127558718357668)) (node (lf 3342667) (lf 8191264183819008819232) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 3383707) (lf 8191291208715307974694) (lf 1663115)) (node (lf 26941055082509) (lf 139646433148952) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1008922871206690900) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485287) (lf 828755799856988180) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161191059) (lf 1144000075715018763) (lf 999913478834339920) (lf 14161191059)) (node (lf 16644571321) (lf 8412724189696705167388) (lf 16644571321) (lf 16644571321)) (node (lf 136903762026697) (lf 136354072559706) (lf 136903762026697) (lf 136903762026697)) (node (lf 14093884496544902529086) (lf 7231871356900223533078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279038238836817932) (lf 981901276328181844) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 8486367067296275890234) (lf 14161633475) (lf 14161633475)) (node (lf 15101321433) (lf 7010438364923710062604) (lf 15101321433) (lf 15101321433)) (node (lf 3277089) (lf 909828290133966874) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 16643981323) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 8486529200181396406336) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805324288167) (lf 7674755338759085572108) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359063) (lf 8560036937906308562980) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7674728330355460833316) (lf 1335429)) (node (lf 1368103) (lf 918828887084204056) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 8412697192288196706376) (lf 129207314784459) (lf 129207314784459)) (node (lf 7047258185) (lf 7674521155976508391444) (lf 7047258185) (lf 7047258185))) (node (node (lf 385055) (lf 9060401176) (lf 8191264189316566958122) (lf 385055)) (node (lf 4228243499) (lf 1144042956669141016) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 9371972926716181774420) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 972885281584218132) (lf 2023651) (lf 2023651))) (node (node (lf 116558232961156) (lf 1053944576715079738) (lf 7674755369545411149892) (lf 116558232961156)) (node (lf 4228341807) (lf 8265060173910305767468) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 136354877866086) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 126453166162006) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 1116994970223034426) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 7010483400919983849484) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 6494001599448057430048) (lf 3424567) (lf 3424567)))) (node (node (node (lf 303109) (lf 3211631) (lf 7674638259462424887334) (lf 303109)) (node (lf 860199) (lf 12885426200) (lf 860199) (lf 860199)) (node (lf 44535388872717) (lf 9372062992111659581512) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609002) (lf 6493974571253223391252) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695919) (lf 136348502523928) (lf 972891880533131312) (lf 1695919)) (node (lf 3288719405) (lf 9371783744745506291740) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 15033172054) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 1044953870738718740) (lf 974951) (lf 974951))) (node (node (lf 1677910037) (lf 109960223178824) (lf 999917877820375110) (lf 1677910037)) (node (lf 9371810785588751483038) (lf 1053936877918928940) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1826911) (lf 101166210834470) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 972891878788300822) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732825) (lf 14630871130) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736550504854519879) (lf 109964048269376) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 13134568226422340206628) (lf 7010528436916257636364) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227973) (lf 118759605141536) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598021) (lf 3506553) (lf 8191237165519779430438) (lf 598021)) (node (lf 129205167038635) (lf 981901273039798296) (lf 129205167038635) (lf 129205167038635)) (node (lf 936861435992506508) (lf 8634103159368411021388) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693613) (lf 8191093040436098662420) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 85771235803164) (lf 999906881764573252) (lf 11879587985)) (node (lf 2523156) (lf 116558702215196) (lf 2523156) (lf 2523156)) (node (lf 117112149942421) (lf 8486511200076538052698) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708339384) (lf 8560009908611962896406) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6862900449933387776138) (lf 1008918473160097803) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 7305577262904345001996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 8265006124671624773776) (lf 15301640203) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436416071) (lf 1026926274868330560) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 936849886958714892) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 8560226086891635212320) (lf 3178833) (lf 3178833)))) (node (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 1044953871946678310) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 1053962166686400536) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 14227783764) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485231) (lf 972874286467776532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013756563) (lf 981879286095626284) (lf 130856380727406) (lf 12013756563)) (node (lf 1414197357364863002) (lf 125354795368476) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 136354476007636) (lf 125359358771296) (lf 136354476007636) (lf 136354476007636)) (node (lf 140204310388927) (lf 8191102048734865047574) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805813403) (lf 1035944471588290644) (lf 10805813403) (lf 10805813403)) (node (lf 46734412128323) (lf 9371846811632964010042) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179297) (lf 8781325796003048243212) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 1044936278955327514) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 17046790270) (lf 12013887651) (lf 12013887651)) (node (lf 128107668971721) (lf 128655746220096) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407143297191) (lf 8781559983183671934988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539287) (lf 828759099465662500) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 8781442902787499622436) (lf 155653)) (node (lf 6778363941) (lf 918820090991050776) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766045382) (lf 112163608428616) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9076870068535266164902) (lf 5682272796012252938260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 85771235328024) (lf 855785095679164458) (lf 112711552868493)) (node (lf 96768634470564) (lf 1053965465221333016) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040845519) (lf 8486484175180238897236) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 909828289731313684) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5704425491) (lf 1144008872681259052) (lf 972885284402790462) (lf 5704425491)) (node (lf 105015911211163) (lf 136349911810076) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905995) (lf 9150639026026098540640) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204243140798) (lf 8191120063133374562326) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805813397) (lf 1117009264881107028) (lf 10805813397) (lf 10805813397)) (node (lf 97926090784102505085681668) (lf 9150503897146556252218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 7010456379322219577356) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 7453376403172240179226) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3506533) (lf 8191291207615796346916) (lf 1597575)) (node (lf 127005338427555) (lf 864793387331960856) (lf 127005338427555) (lf 127005338427555)) (node (lf 8634004080183119200394) (lf 123158724870216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 6272586620770541846548) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302673) (lf 119856096296984) (lf 909828291610361904) (lf 1302673)) (node (lf 11879702699) (lf 8412490002516081475612) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 9150639019429028773972) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 972886381095862292) (lf 1728691) (lf 1728691))) (node (node (lf 47830836387863) (lf 105562176667712) (lf 999917877686157380) (lf 47830836387863)) (node (lf 96114251527134608856825886) (lf 9371864818334892130348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843419) (lf 139654620758136) (lf 1843419) (lf 1843419)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 136348502523990) (lf 10805829783) (lf 10805829783)) (node (lf 7822338331541218279556) (lf 9371927876426256826426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 828752500785184780) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 7674593220167616217120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 882806693175001126) (lf 2483200005)) (node (lf 1333122667527847972) (lf 1026930672914726936) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12249124497688531337228) (lf 9150539935839179931724) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407411765419) (lf 7674566191972782178324) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 837755296490422283) (lf 891817192172601406) (lf 3288473613)) (node (lf 106114751783085) (lf 9371810766343270563868) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 15301640278) (lf 14295916739) (lf 14295916739)) (node (lf 139654621749478) (lf 6051225692985136201750) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 50031738724379) (lf 1035937874518523976) (lf 999917878088810570) (lf 50031738724379)) (node (lf 175926223028272) (lf 8486484153190006341676) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001951) (lf 127555697860712) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326223) (lf 8781650060673777647638) (lf 3326223) (lf 3326223))) (node (node (lf 87046200935750735069642768) (lf 1026943867054456843) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486173379) (lf 8486421113790339317824) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474425509) (lf 8191120057635816423436) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 7674701306558673305632) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 3391869) (lf 8560181054193896308774) (lf 106507)) (node (lf 8633913991695749628042) (lf 1144030862041055256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 128656551526476) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 7305658332095684329492) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1543675923) (lf 1026906486276390940) (lf 1044943977549987910) (lf 1543675923)) (node (lf 170432221659158) (lf 1035913683047989276) (lf 170432221659158) (lf 170432221659158)) (node (lf 972894631594852500) (lf 125358956118106) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007707) (lf 7231862349700968775702) (lf 1007707) (lf 1007707))) (node (node (lf 1286173) (lf 13691347020) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 136350985551916) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621381278) (lf 8559955859918876213260) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391773) (lf 7305676349792728727578) (lf 3391773) (lf 3391773))) (node (node (lf 2885984291) (lf 15436177510) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 8634058116775067467840) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777123) (lf 7453340366678639755276) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342673) (lf 828753601907441700) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 909828290805055524) (lf 548875)) (node (lf 125905692565637) (lf 1008892084880637976) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 116561655005256) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273498697) (lf 6272568606372032331796) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 105562176487448) (lf 118759605223466) (lf 6346382602072256233604)) (node (lf 96768634421388) (lf 1053967664244621336) (lf 96768634421388) (lf 96768634421388)) (node (lf 53331750412365) (lf 9371927890719907987540) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007735) (lf 1044936278552674324) (lf 1007735) (lf 1007735))) (node (node (lf 5704458261) (lf 954865384912748602) (lf 972891881472655422) (lf 5704458261)) (node (lf 104466155389082) (lf 7822284272944942678060) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696389844703002650) (lf 126459138850916) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 8560081966206000955414) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 119852807929867) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 8634031091878768312378) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 972862191302819852) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 8560199061995336056858) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3457383) (lf 8560289139485441769508) (lf 1335443)) (node (lf 126455515504774) (lf 1144016568389681176) (lf 126455515504774) (lf 126455515504774)) (node (lf 1679437) (lf 125357748158536) (lf 1679437) (lf 1679437)) (node (lf 136355080093896) (lf 7453178241490100633620) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433739) (lf 125353386082328) (lf 1044936280431722544) (lf 1433739)) (node (lf 11745452199) (lf 9150359765465805717532) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 9372062998708729348180) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 8191264177221939052564) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838725143) (lf 12886007872) (lf 8781695121958818873412) (lf 5838725143)) (node (lf 140200686117039) (lf 8486457131592242069548) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843413) (lf 101165002874900) (lf 1843413) (lf 1843413)) (node (lf 3326217) (lf 7453376400973216923670) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 1008926169741606923) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 125356808634426) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 7453250305681208459296) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 118759605190694) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 981896874993221656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980293) (lf 8412697194487219961932) (lf 13758980293) (lf 13758980293)) (node (lf 130857655943338) (lf 6272631656766815633428) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 663569) (lf 900805696709787676) (lf 999903583229689918) (lf 663569)) (node (lf 97318457409680) (lf 112160655638556) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922681647172) (lf 1144040757645852758) (lf 186922681647172) (lf 186922681647172)) (node (lf 25233924214) (lf 8559982887014198624278) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590957989897410068490) (lf 1144024265575612488) (lf 1044953874765250640) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 9371927868729675431980) (lf 106115691389089) (lf 106115691389089)) (node (lf 105784551419033653416149022) (lf 6051198665889813790732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 828750302701420570) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454623) (lf 15033171979) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177416278150) (lf 954868679890862144) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 127558718603428) (lf 7674638245168773726220) (lf 127558718603428) (lf 127558718603428)) (node (lf 3195211) (lf 972886381901168672) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 3506557) (lf 8560199068592405823526) (lf 1155211)) (node (lf 24741897609229) (lf 126450683002904) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 139651667968076) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 8560036929110215540756) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10134659219) (lf 10469212171) (lf 1044946176573243466) (lf 10134659219)) (node (lf 16644571321) (lf 8265123215508996046876) (lf 16644571321) (lf 16644571321)) (node (lf 12618104422856248672278) (lf 128657491050586) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089087) (lf 8560027923010472411158) (lf 2089087) (lf 2089087))) (node (node (lf 18143888187405) (lf 116557561380948) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 7822284280641524072506) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818512) (lf 6272568601973985820684) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178785) (lf 7453277323980437848090) (lf 3178785) (lf 3178785))) (node (node (lf 11208532131) (lf 1144042956669141003) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 8634085138372831739968) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777095) (lf 7453376395475658784780) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 7674593222366639472676) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1044936279626416164) (lf 1106053)) (node (lf 125355399856260) (lf 10469212184) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 13422477384) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047274569) (lf 7231799298206673846292) (lf 7047274569) (lf 7047274569))) (node (node (lf 253969) (lf 116557292929048) (lf 7453367404769078444074) (lf 253969)) (node (lf 4228259887) (lf 15435874328) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 8486529211176512684116) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007699) (lf 7305793440084505690132) (lf 1007699) (lf 1007699))) (node (node (lf 85771907383428) (lf 981886982677020730) (lf 972886384317087812) (lf 85771907383428)) (node (lf 35738356244527) (lf 109962706092076) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070875) (lf 136354743648356) (lf 14967070875) (lf 14967070875)) (node (lf 3293443) (lf 909828289865531414) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 123154631229526) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342661) (lf 1026922976333447226) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181459523) (lf 6125039685380314759180) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 7453223284083444187168) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3506539) (lf 828759099599880230) (lf 1089541)) (node (lf 7046750245) (lf 1026926274868150296) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710789) (lf 9150639012831959007304) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076801099) (lf 6051252713483388846100) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695879) (lf 1105944) (lf 8560181059691454447664) (lf 1695879)) (node (lf 16040452263) (lf 8633913981795782049820) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 1144034160575987798) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800663) (lf 8560226080294565445652) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134634630) (lf 1144019866924613643) (lf 8191291226307494019142) (lf 10134634630)) (node (lf 864796144299262110) (lf 981879282807259180) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1745053) (lf 792723702625468452) (lf 1745053) (lf 1745053)) (node (lf 3260685) (lf 8191264178321450680342) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 1053962166686400523) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 9372062984415078187066) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 8191102043237306908684) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 891813892027105312) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3424633) (lf 7453340380972290916390) (lf 1237127)) (node (lf 129204361732267) (lf 1117004865827602456) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 8634085144969901506636) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 7231862348601457147924) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715085) (lf 954848892238331932) (lf 909834889216999492) (lf 10805715085)) (node (lf 12550824083) (lf 8412670146501176623132) (lf 12550824083) (lf 12550824083)) (node (lf 14564368595) (lf 17046683734) (lf 14564368595) (lf 14564368595)) (node (lf 136905775325369) (lf 7674566193072293806102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073885339) (lf 112159514869836) (lf 1044957173837004894) (lf 120409073885339)) (node (lf 106115624272032) (lf 9150593961442522431532) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862875) (lf 828743704692031500) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 7674566195271317061658) (lf 3326231) (lf 3326231))) (node (node (lf 864779649745649808) (lf 1144037459110920203) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259987013) (lf 116561118134336) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 882806691430170636) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 8560199065293870940192) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 3408255) (lf 8560226090190170095654) (lf 1155085)) (node (lf 59926403915789) (lf 1008926169741606936) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 1026937269984608340) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 7453250299084138692628) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403111059) (lf 954857684640038923) (lf 1044949475108126800) (lf 10403111059)) (node (lf 1531963) (lf 8634085118581622439964) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 139652607492186) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902398014) (lf 7453232285785140805654) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1279039888305586188) (lf 1008922873824018516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 7231799293808627335180) (lf 15101321425) (lf 15101321425)) (node (lf 3326241) (lf 936849887898239002) (lf 3326241) (lf 3326241))) (node (node (lf 11476983971) (lf 16644137080) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 8634103152771341254720) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608413863) (lf 972888579582279692) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408215) (lf 8781397866791225835556) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 972885282657959972) (lf 1597573)) (node (lf 319523) (lf 954857684640038936) (lf 319523) (lf 319523)) (node (lf 129206509461699) (lf 8634058121173113978952) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121032777) (lf 972859992816402452) (lf 8121032777) (lf 8121032777))) (node (node (lf 647215) (lf 5771558923) (lf 8560199070791429079082) (lf 647215)) (node (lf 7449468971) (lf 16643981336) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 126458065109076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 8191237155624174780436) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 12482723851) (lf 8560199085085080240196) (lf 954848892909928580)) (node (lf 4228341791) (lf 8412634126500250615852) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 139653412798566) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 128652189450326) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1144016568389910586) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7305631306099873546252) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 828753601639006240) (lf 3522871) (lf 3522871)))) (node (node (node (lf 565253) (lf 3244399) (lf 972874287675736102) (lf 565253)) (node (lf 401445) (lf 1144019866924613656) (lf 401445) (lf 401445)) (node (lf 59928820162573) (lf 954875276960628812) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288167125515646877738) (lf 828750302298767380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7600842271574581133446) (lf 139647037456408) (lf 8560226095687728234544) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 7822284264148849655836) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933443) (lf 1117015860944044118) (lf 5704933443) (lf 5704933443)) (node (lf 974935) (lf 8560289130689348747284) (lf 974935) (lf 974935))) (node (node (lf 2214797335) (lf 109960491614280) (lf 1044953874094161990) (lf 2214797335)) (node (lf 1144019871287591070) (lf 11543429164) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690034775) (lf 909818392448942118) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 8560226081394077073430) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 1117012562409111563) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511682) (lf 9371846814931498893376) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13134550210374361710628) (lf 7305676342096147333132) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342661) (lf 999900283084193824) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204817) (lf 3539321) (lf 7453376409769309945894) (lf 204817)) (node (lf 129205167022243) (lf 1026937269984591896) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 125358016593996) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 8560027921910960783380) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 981870486713761803) (lf 909835988728627270) (lf 14027071633)) (node (lf 20669825044) (lf 9371900838335818137628) (lf 20669825044) (lf 20669825044)) (node (lf 14564368581) (lf 8634085152666482901082) (lf 14564368581) (lf 14564368581)) (node (lf 136905708208312) (lf 6125057705276382412822) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 8043492070650799079562) (lf 1008918476045942860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 9371972904725949218860) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 7453151215494289850380) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244315) (lf 7453232287984164061210) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453079184) (lf 15301959780) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7047028807) (lf 12885606464) (lf 7047028807) (lf 7047028807)) (node (lf 56631493189671) (lf 118759604977676) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 999917875270238240) (lf 3211601) (lf 3211601)))) (node (node (node (lf 81000833945388945089052676) (lf 9059893259) (lf 8560289140584953397286) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 14630469656) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1117009263874195540) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452495) (lf 8560081965106489327636) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 1035922481624170540) (lf 1044957171689521246) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 9371972895929856196636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354006204616) (lf 9371972933313251541088) (lf 136354006204616) (lf 136354006204616)) (node (lf 140204310257855) (lf 8560036930209727168534) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86322065875085) (lf 1053958868151468043) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 7822338323837052616762) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 6051225687487578062860) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 7453340374375221149722) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 1144050653854679160) (lf 15235113123) (lf 15235113123)) (node (lf 8560262142083443769540) (lf 9371999937318829768768) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394310) (lf 972891878117212172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 7305703376888051138596) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 855785095276511268) (lf 286725)) (node (lf 827429) (lf 954848888546885656) (lf 827429) (lf 827429)) (node (lf 1044953874766045380) (lf 8043735289215570313288) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9076870067985174806694) (lf 5903633724897170210836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 94567328481304) (lf 882806693443436586) (lf 95118293049477)) (node (lf 792728653582860428) (lf 15033171992) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 8634058127770183745620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696787118) (lf 936849887495585812) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1946361877) (lf 918836583665713163) (lf 972886383914434622) (lf 1946361877)) (node (lf 102816351084699) (lf 139648446742556) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 136354475212896) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203706269886) (lf 828759098526138390) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805813389) (lf 1144030862645379156) (lf 10805813389) (lf 10805813389)) (node (lf 97926681079912863791333380) (lf 9371864826031473524794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 7305604284502109274124) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457325) (lf 7674755346455666966554) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3539301) (lf 8560226089090658467876) (lf 1204363)) (node (lf 95668720124038) (lf 1026922976333217816) (lf 95668720124038) (lf 95668720124038)) (node (lf 8634058124478226456714) (lf 9150593976835685220424) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1117020816129425608) (lf 828747003763834900) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433745) (lf 123154362794008) (lf 936849889374634032) (lf 1433745)) (node (lf 11879702695) (lf 8486276978811053899804) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 9371999948313946046548) (lf 123709085556881) (lf 123709085556881)) (node (lf 135255098540210) (lf 8560181044298291658772) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5838675991) (lf 105558888153099) (lf 1044953873959944260) (lf 5838675991)) (node (lf 106115691405487) (lf 954857684774584364) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794261) (lf 666609718919331852) (lf 1794261) (lf 1794261)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 139647037456470) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 8634085135074296856634) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442819) (lf 7453223273088327909388) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 972868789714862112) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 891813892429758502) (lf 4630683653)) (node (lf 1400875) (lf 13422362648) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 13690912844) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207851638955) (lf 972865490374623252) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 837755301926486044) (lf 909831590682116158) (lf 5435957261)) (node (lf 106114751766673) (lf 7527172387765978988572) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1144039658134208598) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 6125012669280108625942) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 13422878792) (lf 8781650089261079969866) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 8634058105779951190060) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701855) (lf 5534689831825006821388) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178773) (lf 6051252716781923729434) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919820304) (lf 1035951068658057312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927851487757353094) (lf 8633995066380284166208) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 125909316706469) (lf 8781415867995595816972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 8560145022098342395936) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 3416479) (lf 7674755353052736733222) (lf 221195)) (node (lf 1417261) (lf 119852807929880) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9150639015030982262860) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324271) (lf 7453232284685629177876) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812111379) (lf 1053928081825431563) (lf 1071965575314260038) (lf 1812111379)) (node (lf 170432221462550) (lf 1053928081825906716) (lf 170432221462550) (lf 170432221462550)) (node (lf 47834326425623) (lf 9371972930014716657754) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007675) (lf 7453223278585886048278) (lf 1007675) (lf 1007675))) (node (node (lf 18143888236565) (lf 1144026463994478603) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 139649520484396) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915530023070) (lf 8781316788803793485836) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440925) (lf 7453250302382673575962) (lf 3440925) (lf 3440925))) (node (node (lf 6644080675) (lf 1144040758250029158) (lf 6644080675) (lf 6644080675)) (node (lf 12101532530700077023300) (lf 119859653066816) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108608643271) (lf 8191210129628363997196) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 7010510435711887654948) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 936849888569327652) (lf 286739)) (node (lf 94569074278532) (lf 1026906483658555416) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 9150539933640156676168) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274597) (lf 6493929535256949604372) (lf 7047274597) (lf 7047274597))) (node (node (lf 7526974222789667537028) (lf 109960223064088) (lf 999900283755282474) (lf 7526974222789667537028)) (node (lf 1433647) (lf 15301640216) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 8634085149367948017748) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 7453340371076686266388) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 102260353220619) (lf 8560226103384309628990) (lf 5704491029)) (node (lf 102816283967642) (lf 8633941012189639344172) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844702937114) (lf 9371981942711529554020) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 855785094336987158) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 119856096297046) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 116560715481146) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 8191048000041778364428) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 8560226083593100328986) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3359083) (lf 8781695104366632828964) (lf 1597587)) (node (lf 1035923583015338118) (lf 954868679756480536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 9150611991234194735176) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080077512) (lf 7674539170375017906196) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695883) (lf 125351036649483) (lf 972885283463266352) (lf 1695883)) (node (lf 12819226795) (lf 7084387479601361141788) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 1026940568519524438) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 8560199058696801173524) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044749778962) (lf 12885426187) (lf 8191264204709729747014) (lf 10256777031044749778962)) (node (lf 140200686117023) (lf 8634031084182186917932) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843405) (lf 909809596355919894) (lf 1843405) (lf 1843405)) (node (lf 3178765) (lf 8560181045397803286550) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 1008926172627337306) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 126456320278586) (lf 1630279) (lf 1630279)) (node (lf 57731139264581) (lf 7305658327697637818380) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408193) (lf 8560081971703559094304) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 999900283486847014) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1026932871938015256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 8634058123372137234508) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207784521898) (lf 6493992585651732906004) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288604689) (lf 918820090991050763) (lf 1044939579503476798) (lf 3288604689)) (node (lf 105564995960976) (lf 9150503880653881835548) (lf 105564995960976) (lf 105564995960976)) (node (lf 186922681647124) (lf 15704342614) (lf 186922681647124) (lf 186922681647124)) (node (lf 25233924200) (lf 6125039690877872898070) (lf 25233924200) (lf 25233924200))) (node (node (lf 102815008792731) (lf 954875276826345483) (lf 8560289163674697580624) (lf 102815008792731)) (node (lf 106115691323553) (lf 8412724198492798189612) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424664121374) (lf 6124985642184786214924) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211543) (lf 7010483408616565243930) (lf 3211543) (lf 3211543))) (node (node (lf 106113677893777) (lf 15033524320) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 8043735284817523802176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1044961022799544484) (lf 972874285930905612) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244363) (lf 8560181050895361425440) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 3539325) (lf 8781559997477323096102) (lf 1269899)) (node (lf 59926403964965) (lf 128649974693912) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 9372062994310682837068) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 8781397857995132813332) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403094675) (lf 10470121500) (lf 1071967774337515594) (lf 10403094675)) (node (lf 2031801) (lf 119857237147676) (lf 2031801) (lf 2031801)) (node (lf 123709622493385) (lf 9150639022727563657306) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826438225983) (lf 6494001593950499291158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305635348) (lf 981901276059746388) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161600707) (lf 864793388808405050) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818464) (lf 6493929530858903093260) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211553) (lf 855785094605422618) (lf 3211553) (lf 3211553))) (node (node (lf 11476967587) (lf 1144042957541720170) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 123158187999296) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777063) (lf 8191246158425383026700) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 972868789983297572) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 7453340379872779288612) (lf 1138821)) (node (lf 1026915284114751620) (lf 1144000075715018776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1144024264971305032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 7305586274501646270484) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385041) (lf 116553869885451) (lf 7674755355251759988778) (lf 385041)) (node (lf 7449485359) (lf 1144040757645852696) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 8634103163766457532500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 7453367392674450538516) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 1026922976333217803) (lf 8191246189211708604484) (lf 954848892909928580)) (node (lf 69823350956091) (lf 9150485875051465343020) (lf 69823350956091) (lf 69823350956091)) (node (lf 14698569931) (lf 139653278580836) (lf 14698569931) (lf 14698569931)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 125353654517846) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 1053944574500323386) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181459491) (lf 6272613637970259607564) (lf 7181459491) (lf 7181459491)) (node (lf 3359031) (lf 972867690203217952) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106501) (lf 3178861) (lf 7305703377987562766374) (lf 106501)) (node (lf 401447) (lf 1035933474257109016) (lf 401447) (lf 401447)) (node (lf 42336231399437) (lf 136352864600136) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 6125039689778361270292) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 196619) (lf 972888581998198832) (lf 1433759)) (node (lf 16040583343) (lf 102265050841116) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1026943867054456918) (lf 1728595) (lf 1728595)) (node (lf 1040503) (lf 8781587009179482718228) (lf 1040503) (lf 1040503))) (node (node (lf 10604437638) (lf 918844284206678088) (lf 8560226107782356140102) (lf 10604437638)) (node (lf 1144019871287689390) (lf 1026915279752052780) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1679517) (lf 118758262661156) (lf 1679517) (lf 1679517)) (node (lf 3293453) (lf 8560199059796312801302) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104918) (lf 1053962168901124186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027664488512367419458) (lf 7822320312737077985344) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 59930162274341) (lf 8560036924712169029644) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 909828290536620064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3449251) (lf 7453367402570055188518) (lf 1368199)) (node (lf 102815948431523) (lf 1144026463994478616) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432077) (lf 123158993305676) (lf 14027432077) (lf 14027432077)) (node (lf 7315742765) (lf 7453223277486374420500) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456909) (lf 85770967367708) (lf 936856486981271620) (lf 11879456909)) (node (lf 102266595197074) (lf 8486457122796149047324) (lf 102266595197074) (lf 102266595197074)) (node (lf 119311307530437) (lf 1144050653250650198) (lf 119311307530437) (lf 119311307530437)) (node (lf 136904835801273) (lf 972865490508840982) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073901723) (lf 981896874993221643) (lf 8781695136252470034526) (lf 120409073901723)) (node (lf 106115624206496) (lf 8634103141776224976940) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202833862863) (lf 7010429357724455305228) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408153) (lf 972865490777276442) (lf 3408153) (lf 3408153))) (node (node (lf 1008894837821505680) (lf 1144037459983581280) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4899528773) (lf 9371900858127027437632) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616135) (lf 891813890684928012) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 8781559994178788212768) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42334217707533) (lf 3441023) (lf 8781587019075087368230) (lf 42334217707533)) (node (lf 11068262641749675245580) (lf 1026940568519524376) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 1035944469373567060) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 8560054943508725055508) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013723795) (lf 954857688331354156) (lf 122060287705182) (lf 12013723795)) (node (lf 34638576050203) (lf 123155772080156) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454554312) (lf 9372063002007264231514) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 14093884496544365527102) (lf 7674593214670058078230) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521223397525) (lf 1026937272333533268) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 8486403096093294919738) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321377) (lf 7453160222693544607756) (lf 15101321377) (lf 15101321377)) (node (lf 3457321) (lf 118759605092378) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 17046757502) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 125357211287616) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143526599) (lf 8191264172823892541452) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 7453250307880231714852) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 972886382169604132) (lf 1138823)) (node (lf 385063) (lf 981879282806915096) (lf 385063) (lf 385063)) (node (lf 129207314800843) (lf 119860189937736) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835916005) (lf 8559964871516177481748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9961593105864873607178) (lf 9328836632) (lf 8781695107665167712298) (lf 9961593105864873607178)) (node (lf 4228243495) (lf 17046683672) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 9150621005030519259220) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 8560172037099036901396) (lf 2023603) (lf 2023603))) (node (node (lf 116558702747780) (lf 12483387450) (lf 972891881875308612) (lf 116558702747780)) (node (lf 8523341883) (lf 8633995055385167888428) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 136355146301546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 1071957876451164182) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 1106006) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 8412697184591615311930) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 7453205258689818394636) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 7010510433512864399392) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 8560081975002093977638) (lf 1409392645)) (node (lf 7046832165) (lf 954873077803057176) (lf 7046832165) (lf 7046832165)) (node (lf 12249124497688531386436) (lf 8265096220299510841420) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176132714901618730) (lf 7010483405318030360596) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1187857) (lf 139646432641035) (lf 999917876343980080) (lf 1187857)) (node (lf 4362477615) (lf 8412580074508629049372) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 1144037459110920278) (lf 5704933395) (lf 5704933395)) (node (lf 17114800375) (lf 8781650059574266019860) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 981894678989979720) (lf 8560289158177139441734) (lf 2214797333)) (node (lf 1144019321196232862) (lf 1116987273641639980) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825498701915) (lf 114361558327376) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 999917874599149590) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 1144034161180262490) (lf 53330676293661) (lf 53330676293661)) (node (lf 113812943986883) (lf 7822338327135587500096) (lf 113812943986883) (lf 113812943986883)) (node (lf 13134568224772871192612) (lf 7453250294686092181516) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162439) (lf 1044936279357980704) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598041) (lf 3187075) (lf 7674737338654227218470) (lf 598041)) (node (lf 6862972516324592599178) (lf 1035944469373550616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 9371972922318135263308) (lf 5436465227) (lf 5436465227)) (node (lf 13429720636300764741676) (lf 6494001592850987663380) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14027202705) (lf 981870490002604060) (lf 936857586492899398) (lf 14027202705)) (node (lf 20669825044) (lf 981870486714236956) (lf 20669825044) (lf 20669825044)) (node (lf 14564368533) (lf 123159932829786) (lf 14564368533) (lf 14564368533)) (node (lf 136904768684216) (lf 6272631657866327261206) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 8043618172539944263818) (lf 1026932874555457612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 128654404042796) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 7674512144379207122956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 972868789312208922) (lf 3277083) (lf 3277083))) (node (node (lf 1008911880453062800) (lf 1144039658134208523) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729796874309) (lf 1144019866924793920) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 999900281742016524) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 1044953871544025120) (lf 3244369) (lf 3244369)))) (node (node (node (lf 81000834017446539126980612) (lf 109960223064075) (lf 8781650069469870669862) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1144034160575987736) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1144030862041071700) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452463) (lf 855785094202769428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 1053936880133685292) (lf 1071978769453793374) (lf 7748434236364146507923)) (node (lf 1414197357163397146) (lf 126454307012636) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 136354476007624) (lf 126458870415456) (lf 136354476007624) (lf 136354476007624)) (node (lf 140203773386943) (lf 6494019608349008805910) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (node (lf 55530505183301) (lf 918836584336949306) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272273) (lf 6125012663782550487052) (lf 15101272273) (lf 15101272273)) (node (lf 3260715) (lf 7453367395972985421850) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 774704900767711256) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 136352327729216) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9076870068535266394278) (lf 999917873928060940) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 7453277329477995986980) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 882806693040783396) (lf 548869)) (node (lf 6778363941) (lf 85767678558232) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 8486457146985404858440) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 6051207677487115059220) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 102263641554968) (lf 909828291207708714) (lf 112711552835717)) (node (lf 96768634470540) (lf 1144037459110920216) (lf 96768634470540) (lf 96768634470540)) (node (lf 1712209) (lf 119860995244116) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 118759605043220) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46731190542357) (lf 918836587893719098) (lf 7674755366246876266558) (lf 46731190542357)) (node (lf 104466155454634) (lf 8633913990591875072044) (lf 104466155454634) (lf 104466155454634)) (node (lf 50033349713947) (lf 139653010145376) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148553160883421374) (lf 7674638250666331865110) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10537312397) (lf 1144030862041055243) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115941660810297348) (lf 8043735281518988918842) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 7453178237092054122508) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 972888580521803802) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3359079) (lf 999917875538673700) (lf 1335435)) (node (lf 1035923583015338118) (lf 1053944574500093976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 9371954905720602493000) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355080093924) (lf 7010456383720266088468) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695889) (lf 123151744958475) (lf 118759605272624) (lf 1695889)) (node (lf 12819243183) (lf 8633850931400998748188) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 136353669906516) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 7674755343157132083220) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371475) (lf 1008911876090232843) (lf 8560289157077627813956) (lf 47830836371475)) (node (lf 106115691405471) (lf 8043735273822407524396) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794253) (lf 792710508485935116) (lf 1794253) (lf 1794253)) (node (lf 3227913) (lf 972885281718435862) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 139646433148939) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 123157785346106) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442787) (lf 972867688861040652) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 8191102054232423186464) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 909828290939273254) (lf 10000375941)) (node (lf 32438747504683) (lf 1144024264971190296) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 1117004865827684428) (lf 14027432139) (lf 14027432139)) (node (lf 130857656139978) (lf 8560009907512451268628) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 270353) (lf 864776894657298443) (lf 936853188446388286) (lf 270353)) (node (lf 864788446912544912) (lf 7822320292945868685340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 981901281160872082) (lf 15435874390) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161192) (lf 828747003898052630) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590831888008332066826) (lf 13422911560) (lf 8781695125257353756746) (lf 85232590831888008332066826)) (node (lf 175926222913568) (lf 119858310889516) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364451415) (lf 5682263784414951669772) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 6125039693076896153626) (lf 3195157) (lf 3195157))) (node (node (lf 87046201075363972919787536) (lf 1053965465221333003) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486430125394151096454) (lf 112163071557696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 828759097855049740) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408201) (lf 972885282389524512) (lf 3408201) (lf 3408201)))) (node (node (node (lf 352267) (lf 3441021) (lf 972888581327110182) (lf 352267)) (node (lf 26941055131685) (lf 123151745466392) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 9371999943915899535436) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538450182222) (lf 972868788909555732) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1812127763) (lf 1053928084040663068) (lf 936859785516154954) (lf 1812127763)) (node (lf 1573049) (lf 10469687324) (lf 1573049) (lf 1573049)) (node (lf 52232641372183) (lf 126458467762266) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007725) (lf 7674584207470803320854) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236557) (lf 116557292945492) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 7379562422871689527354) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 5682272791614206427148) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7674611231267590848538) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 15704342539) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 9371927879724791709760) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608643239) (lf 7453367388276404027404) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 7305658340891777351716) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 118759605174308) (lf 548883)) (node (lf 125355869642914) (lf 1035913683047514136) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 981894675970048072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 828744804740546580) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 112155286503435) (lf 1044936280029069354) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1144039658134208536) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 123159530176596) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 972881983049285652) (lf 974931) (lf 974931))) (node (node (lf 5704425477) (lf 102263910219834) (lf 999917877283504190) (lf 5704425477)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 12765696388194831515674) (lf 128658162139236) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 882806692101259286) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 123154362794070) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 9150539925943575281722) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 6125057710773940551712) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3391851) (lf 828755801064947750) (lf 1597603)) (node (lf 3288653861) (lf 981890277923356696) (lf 3288653861) (lf 3288653861)) (node (lf 59928820162635) (lf 126457259802696) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 972862191839690772) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 126452897726488) (lf 8191237171017337569328) (lf 1302663)) (node (lf 16040452267) (lf 837755298369716252) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1035947767908483158) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991351) (lf 8781559987581718446100) (lf 991351) (lf 991351))) (node (node (lf 86871553228934) (lf 1116998269764829248) (lf 8781560015069509140550) (lf 86871553228934)) (node (lf 140200551866543) (lf 116559775957036) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843357) (lf 909811795379175450) (lf 1843357) (lf 1843357)) (node (lf 3195149) (lf 7674755344256643710998) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 1026940568519524363) (lf 12819095703) (lf 12819095703)) (node (lf 43435608825923) (lf 9371981919621785370682) (lf 43435608825923) (lf 43435608825923)) (node (lf 55531981545509) (lf 7453232280287582666764) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 855785095008075808) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 1044936279760633894) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1035940071326973976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 119860458373196) (lf 13758980237) (lf 13758980237)) (node (lf 1071985919098699946) (lf 828752501322055700) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436088337) (lf 954848891969896476) (lf 1071961177267748926) (lf 5436088337)) (node (lf 105564995944592) (lf 954848888681562140) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531270608053633044) (lf 1144042956669141078) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775456473) (lf 828750302432985110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102814874558611) (lf 954875280517398604) (lf 8781650092559614853200) (lf 102814874558611)) (node (lf 106115288670369) (lf 8634085127377715462188) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658223678075989245982) (lf 6272559594774731063308) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227927) (lf 7305631313796454940698) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454621) (lf 1117015860944044043) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 8412670166292385923136) (lf 1646665) (lf 1646665)) (node (lf 125909249589412) (lf 8560081960708442816524) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293515) (lf 7674755349754201849888) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1400971) (lf 3359103) (lf 972891879862042662) (lf 1400971)) (node (lf 59926403964941) (lf 704536) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 981901273039814740) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 6494019607249497178132) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013707411) (lf 1116978478555529244) (lf 118761215950928) (lf 12013707411)) (node (lf 16644571321) (lf 9371927859933582409756) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930389) (lf 9371999951612480929882) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544902529118) (lf 828753600967917590) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279039888305635340) (lf 981901273039798283) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 8265006138411358617658) (lf 15235342531) (lf 15235342531)) (node (lf 193520556703776) (lf 828744804203675660) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244321) (lf 882806692369694746) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 16644104312) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 9371954901322555981888) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805324288199) (lf 8781541968785162420236) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539285) (lf 8191102056431446442020) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 972881984123027492) (lf 1204357)) (node (lf 125355869642884) (lf 864785690750451736) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206375243971) (lf 8265123239698251857992) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121032805) (lf 7453160227091591118868) (lf 8121032805) (lf 8121032805))) (node (node (lf 385035) (lf 116557561364504) (lf 972888581595545642) (lf 385035)) (node (lf 3154468903) (lf 15704342552) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 125358553464916) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1666398940256026706) (lf 7674728321559367811092) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 116558702747794) (lf 1035930177937129530) (lf 8560181070686570725444) (lf 116558702747794)) (node (lf 8523358271) (lf 7822338316140471222316) (lf 8523358271) (lf 8523358271)) (node (lf 14698504347) (lf 128658296356966) (lf 14698504347) (lf 14698504347)) (node (lf 3326211) (lf 118759605059606) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 126452897726550) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 12482953274) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 8560027928508030550048) (lf 3408183) (lf 3408183)))) (node (node (node (lf 172037) (lf 3162479) (lf 7453277330577507614758) (lf 172037)) (node (lf 7046832167) (lf 1053947873035026456) (lf 7046832167) (lf 7046832167)) (node (lf 59928820162629) (lf 139651399532616) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261609034) (lf 6272613642368306118676) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695903) (lf 1138712) (lf 8560199074089963962416) (lf 1695903)) (node (lf 1450033) (lf 9150422815860589019164) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1035951066443415638) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 999917874464931860) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 954873081225707592) (lf 8781587036667273412678) (lf 18143619768341)) (node (lf 1144019871287689374) (lf 1035922479141011500) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1008926177527169180) (lf 1044925281758674980) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3326221) (lf 8781559988681230073878) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 14630469643) (lf 1318945) (lf 1318945)) (node (lf 12027736546106405347394) (lf 8412616123096857378880) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 13134568226422340206660) (lf 828755799320117260) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3195205) (lf 936849888300892192) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3473785) (lf 972885282792177702) (lf 1630343)) (node (lf 129204227498147) (lf 116554004594712) (lf 129204227498147) (lf 129204227498147)) (node (lf 13758931085) (lf 9150593979034708475980) (lf 13758931085) (lf 13758931085)) (node (lf 7315693645) (lf 972867689397911572) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 85767678558219) (lf 118760410644548) (lf 14026940557)) (node (lf 2523172) (lf 8634031075386093895708) (lf 2523172) (lf 2523172)) (node (lf 14295916741) (lf 8412724223781565628506) (lf 14295916741) (lf 14295916741)) (node (lf 136905708339416) (lf 8191075027137100775446) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 120409073868947) (lf 981896878281670732) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115221553312) (lf 125355869110316) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202833862815) (lf 7231790286609372577804) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162395) (lf 7453223280784909303834) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453079196) (lf 1053967664244621323) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729796874311) (lf 981890277923536960) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 909828289194442764) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 972891879459389472) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 999917875672891430) (lf 42334217805837)) (node (lf 11068532859376786292772) (lf 1035947767908483096) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040730831) (lf 1053958868151484500) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485263) (lf 828759098391920660) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161207443) (lf 94567328825388) (lf 127557845844072) (lf 14161207443)) (node (lf 1414197357364863018) (lf 9371954881531346681884) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 123159866671304) (lf 8486529217773582450784) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310388959) (lf 972868789043773462) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223397517) (lf 1026937269984591883) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 109963645616186) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 7674521151578461880332) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 999900282681540634) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 17046683659) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 9371981922920320254016) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805726941383) (lf 8560199054298754662412) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 972870989006585892) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 7674755351953225105444) (lf 1204359)) (node (lf 843815) (lf 1053936877918584856) (lf 843815) (lf 843815)) (node (lf 129207314768067) (lf 9150566955237920948296) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108608659657) (lf 6051225691885624573972) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187979) (lf 119855827861528) (lf 855785096081817648) (lf 1187979)) (node (lf 7449468967) (lf 7822194192156302082076) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 9371981933915436531796) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 8781532965983954173972) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 900825487650652224) (lf 8191291225207982391364) (lf 1237015)) (node (lf 8523341871) (lf 112161729380396) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 139653681234026) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 7453340372176197894166) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 704523) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 8634058113476532584506) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 7674566187574735667212) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 7305658338692754096160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 8781442903887011250214) (lf 2483134469)) (node (lf 860197) (lf 109956934729752) (lf 860197) (lf 860197)) (node (lf 12249124497688531386380) (lf 8634031101774372962380) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407411962059) (lf 7305631310497920057364) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 139277) (lf 139647305891864) (lf 8781695110963702595632) (lf 139277)) (node (lf 4362477613) (lf 8633941003393546321948) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 1035953265466703958) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 8781695095570539806740) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261025489527685140) (lf 1008916276754251848) (lf 8781650087062056714310) (lf 1261025489527685140)) (node (lf 1581121) (lf 1144008871808516140) (lf 1581121) (lf 1581121)) (node (lf 53332690034719) (lf 14497022075) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260687) (lf 1044953870872936470) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293657) (lf 1144034160575987723) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007083520195) (lf 918839882871832640) (lf 127007083520195) (lf 127007083520195)) (node (lf 13134568226422339960868) (lf 7674611223571009454092) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3211591) (lf 1071957877122252832) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188989885655154692) (lf 3219847) (lf 972886382303821862) (lf 1188989885655154692)) (node (lf 8633859947400709554314) (lf 1053958868151468056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 126457528238156) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 828753600833699860) (lf 1957999) (lf 1957999))) (node (node (lf 936845490254913676) (lf 1008892084880637963) (lf 118760544862278) (lf 936845490254913676)) (node (lf 4228177943) (lf 1008892084881113116) (lf 4228177943) (lf 4228177943)) (node (lf 119311307415701) (lf 9150593986731289870426) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 6493992586751244533782) (lf 1040507) (lf 1040507))) (node (node (lf 8043618171440365453450) (lf 1053954472319729740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 9150638997438796218412) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479582) (lf 972858892767887372) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326235) (lf 828755800259641370) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 8412697187890150195264) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 1044936278015803404) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260753) (lf 8560289137286418513952) (lf 3260753) (lf 3260753)))) (node (node (node (lf 95118293082253) (lf 85770966892568) (lf 8781695105466144456742) (lf 95118293082253)) (node (lf 95119232770189) (lf 1026943867054456856) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 8265123246295321624660) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983758) (lf 882806691967041556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 11543085067) (lf 1071984267011932264) (lf 1220629)) (node (lf 105015911276715) (lf 128653330300956) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 9371981940512506298464) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204243271902) (lf 828755799991205910) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10537361549) (lf 14227767307) (lf 10537361549) (lf 10537361549)) (node (lf 55531042054213) (lf 8043699252721969889338) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272225) (lf 6272586616372495335436) (lf 15101272225) (lf 15101272225)) (node (lf 3309867) (lf 7674728324857902694426) (lf 3309867) (lf 3309867))) (node (node (lf 3020202019) (lf 864776894657298456) (lf 3020202019) (lf 3020202019)) (node (lf 1044949476249747652) (lf 139650862661696) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8781695141208057757862) (lf 8781650055176219508748) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440987) (lf 972874287541518372) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p37269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27438a812ca5fb035497d442980e210a297dc055054a02ea97cc3df09294bde05392f581720b2a979c56709354bc6127800d02894bbe35d9172a5db00d403e52eb813a1d04974c80d107e19b2973c0a705994b9622e835f25c70f641db52e1855e1a1296fc58309614b7614092448e2700e40f18713049d1d0e3a1809ca5b7099416552d9827604b296bc0a325ab02d416552d38e4e1f72968c7390139211e43288470d2d4b3e1f684b0a59b04945cd52cb809a044a964c03b07c2017a963c56909351e9e41e87a6a467027491981c6a58b02d416652c384ca0b1a960c34f257f0a0416752378022027491b870ca57b20343bf523b80de48ea95dc0eb257104ce0298132a30b15a42309184a573014c0d88130a563014c07592b08f7321343dc52b783da0a1a95ac0eb025d4ace02992b1834604c23e2c7a90f894abe1a482cca4ab495404e52ad809209fc955c1ed04191cee39d809ca4730bd404e92390289461604e849b230a1ce2954c6c505d94a9e05f807900be4a96393873084970bd412552a3897e14ec28552a18a7633ea914c05524514a7e0d582a706714a5e05a9296a53b019c125529b857e0d1a3cfc8650f3d4a6641e877ca52f028c166529581aa4a1a949c0d905994a463f187a90e6d0f1602b847306c60f12947c77f101a1cd2946c0d505020b1a945c2a50599496e03580d50502496a944c8530f5d1c6638c87e295af4a24082810b15ad4a2652f810d14211c4e3bf8011101a1c4a943c2810595089615282248d931b24942c6e910a22194431528384864a063c7877590861dd293fc6d505d949f602980eb026549ee25c92128e3b1c743f65229854a48a293cc4b30ad949de35486c8a4eb21cc3fec8650ff949ce1f784ac95332a6453c854714d9214e42a88528fcf1d0404e47ab90ca1f9a3cec3430f561e72379c6b30a821bca938c1ab067948b6069922c90df21c4437920aa4df11dc05d526d814e1a12097c053035e04ba935c24d0ef3027491b87788eef21743bb5269835e04d2933c76f0e4f2134393413580a604d2932c2d723ee0be2931c8710f39498605b833ca4bf0b5c90486c88e5f217c39751738d2e1ba48b98844a4bb1c84379525b8092022a92cc85f0ef1495e0c68167013a01ec92ac73910ba1cb2929c7c50e33027438c87428e7b1cf404e525186b6493e04e83b70e7a1f0642687c0a49b0d7c925c4e7077549262188a50a48f01c43c3c47101751d3e426874e8e2b1d3c426873c858302743a082c10e2a1e1a922c049041948b6035818124591d2e42e874aa45f02749178722a4870ac4920c055044948fe41e875ca47b217c3ac523b83da098a3dec85d0f7948e63ac923790be1cea91ac76b038548ce917876a82bb01b40ae523181d604ba3a3c85f0e8d468e03891a2905f21cc10bc865105d083e1078019042d058603680f302c148be42e8738a45b011c045522b80aa0ac4914c1eb0449489e02a82b103d6089a912d1670d8d488e1539188a443015c1b183c8a43f006c017820ca43b1ac48b4c6f10e4321bc390886190c21ba23cdc06d02c10cde3549168866b0cdc05a83348e3f1c7c3cd51f7a3ee1e7290dc1f503ee1a9290cc21f1ded485e27892158c421b5a909c4cd24231fb4365871d8e3a2162907c1bb0ad948360a1816ca4171aa43c6520990a21e2e432878a8e171c2c903c7d9092d481635b83b309d1480e05c8562a403469c01847ab8e421eaa8ffc6b50de547f60df8344a3f71eac3cac8710f291e3636f86f28e371e341a2871b0f5d47e643791f790e21e228fac2d923531ba48d4878ca3e7049417151f1843e0b82424c8490d2d47be3b287e990aa1fa23fdc7fb10e21d828f6c6bd0e0147ae06d8356a3d3200c40c87a2a3cf1f948f2c8710ff5478e34b87ff10aa21228f0c4e923bf1f943f8c8710fe14776184830b05a2097a8edc76523b321543c651d7805600b42d451d583f60abc12f51d38d76049427551d1855a09728e7c6c7239b15ac259c85310aa2052254c4a9014e12ca8e5c6b5062e0b828e4c4b70995471e00b802d074547160f781ed0619470e184830d00de07b4156825ea3830ca418451bf8a56075c0ea81a506a146f60778112a3030dac8c051bb80e211e41b58428a373044c0158212a36f028c053855ca36b11fc0d8855ca367029c05b81d4a363015c1e24751907a1d428d7c5e50bde1a928d6c0ad016600c28d5c6e9103e46a642a8866a34f07bc0f886a4a34b015c23c83c4a34711ec21451a18d7a156a8cfc0570dae1afc1e6519d890602ea8cdc4752333069c2ae519788ba1262403c85d100d4656075811483bb028405781d883af077405181d6a32713cc36e51918d7a1b6a8c7c57b231b11d4258518b859a02d40ec518981b2461e1a782cca30b21743ec518385521a1a8c0c07108f210828bfc1a70aea07528bec07106ca45f22afc47300ae0f9c1b183c68ab7157c05b855aa2fb11142388420a2f71ba41a1886310ca1eb28bcc6e3081a194c8bbc50922eb1ba43fd917390e221828b8c1f304b92076432881ca2df1ba43c2884310d145b6371840d0a1d45ae25084a7017545a636486f122cf213c8b2c87110dd458e35686caa2c303ec0ad515f8c361b328aec6af0d95131626184c50061456e372831105ed08b60f982ab04594566371853b097e14228abc21f0485) (ReplayFast.packedGroup 6 0x78c96e8fe8a7ab0bd40cb8144a7a70f3c06a834f059a02e492e53d1854e4f129e7d23d0eda07029e6c34927970a9c16653c9864e02ea9e3c2a703664c6a8cec1b323394f1634386852787167c326534d831a4d329b1c35b076940de81b936321454f0602883a2a6ab06bc0299354a77f04c401691b0a77b070c03d93bb8e5e1db29d6c48327594ee623f83cca33b0ad48ce53b788fe0f2a9dac5990c994ece2cf8600a763499c0e153af88fe46c29d6c6fd27214d661359358a75700d405f928ea75314bc0ed51f7a3ee0bda9d3c43900f520468f288110ad542de29683a2a06f4d8c81b8239216d4e960178212a74711cc8d853a187d646c293fc5eb079942de85b927f21694e7e09687510e214976069925ca73b171c36a862ca737069409a539981ae061c22a808ca72f0d8c8d8539586c60e8a9c9c02f074948d640c9234a7230ad4343538f8dfa15942918562a71b058c08d538b836615729c4c80d0cd54d8e11a9362a70f0d8c1e65385830a074a9c1c2f306651d760a2875d049d4e061798144a6ff3f3c23184611faa1bf47e8537da34e08529bdc1950e763aa423085791d554de60ed93778a5e074a9bac7170f114dce37e8338a6e316040ed536f88e60f329b6c535011d4dae10681f10c994da61b183eb074d4d9e3ec8494a6cb1bf415a833aa6c709049b1906a8d2f1fdc34b5363a08e49fc833536190be46f408985c301e21a9436882eca6bf171c107535d879e0f8c1ec906720d6416c26f85c706c60e9a9adc48d03854d6601f81e3251f01e4947824c86d30da41b386a4a6af066440c531d88c6125a98bc2e126271e543c4530f8e421bba92bc16924ad4be643188170ad54bc607592a7809a4a9a976c53302314b8e06d84aaa5b310f43eb8862a5a30fc41e552c781d64b2a953c1190a66044a932c6d50c5549762c084b0a4af0394438477f85321dfa926c063262d47fe36f925ca37f030492b51b981a24c4a389c0670e25462e232930e90e30a64978424b80ce092a436c0cb25f121ae23092c690d3119c926486780c64a9a432c533237d217e02691b890bb03648c5485580ae4c72426c18f25b1212e22f92e29093018c97648438dca4992420c04d04190cde36f8336907f1b7c8ff463d8dc218f231dc6e10c7518e637086388c6f1b8431b450d8dc61432284c6e30a110516032814480fb018c03e424d80ce09320a3c065028d052e032814a80f3018c03c441180d210420a4c0650291103e034840e882701a4209407b80c601ea127c067049d105603484148ddf1b7c37742f78dca0bda287c6e30a1d142e371850a85fb1b9417e42fb8dca0bea17cc6e505f11bc636f86f08deb1b7c37a483d90aa21223fac8550fe91e6642a8798903f215440f483790ca212a3e9c8650fa51d8e43287628e1f21343874749909a1d2240cc85d25a11c2642e87088f93217441b47b590ba1f223d9c7b50f651e963da87a48f271ed43c947698f6a1da240bc819102d200e40c88028fef20643fb47ed90321fb23ebc8190fad1d9e40c87669063210c418482b908620aa3eac8430fa9208642188208e2f21c438b482d90e220b2413c871104d1ea63d48840901f1ea440747e38f521f8a3ddc7a90f752036406883e901720f44054771907a1dc2386c85f0e191ede42f87b68dd321b4374486390d61ba2425c8630dd1211643486e8906b219c374469790961a5a38bc8450d2d197641a865c80231c5c00847118e220042387c70f00211c3638680108e131c240085351831a4d42984c4732611089602a8224a5471b8c95146f38dbe1bca90bc6bf242d475603791d4a3a301bc8e851bd809a46f28c7c0db231d10860388420812301ac048408f80d6023a211c0710845109e038842684530154114422780aa089a115c0550455098e037826284bb01bc12e425f80de097a8b8c06f22e109860378260878f015c1e3408d80d60232045c06b011504c60298130a2c301b48b0415b80da056a0acc06d02b1057e036815e8793015c1e443cb80ae0f2a8d2c36b234908b602a822ca6ab0ad493753538b360dd2918c05324614d4603280e502ca05129a7c5a500611e163c788430f094d363ac81c0a693034c03592f102c64d229a5c1a302694d26046852d03a94d1e07080eb25e24cee99d816702ca356a99dcd9d02d239023bfc06705ea093c3bf880d0e6a4bc40018078a5e3019c0cb82f5267605123acc0670ee21db441e885f0efa1d64978519b8af6466a9a2c53102354cf6032933ca68701940b18181028a039470b5341834e15e40ea43cd80ae0f3299fc4dd02394cf60a5933b8eba093a99cc579266f069c2b15299a366158a3aed2990eb94cd6823933385be3c4a998c54116651f463d487d0a65f1cb43abc85d0ead4cb603180c304e200fc03c532b81aa0b32994c02d07514c9e0d180baa64b028c05385648ef31de412753238d6a45ca990c2af0d114c7e28391728e7f11fc302409d8e7e027298ec0dd08e602ea98dc0dd263311d405d5317a4aa01f2556c31715594c5615482cca6270f6424b473986820702385c09d0e161ce2988c7bd0e454c3e034925325c94c3691e87bea617058c0e9530980aa0fbc2f983ca8e8302743a0880d107e1bb4336530781ba4c0a982c7bf0f97217c3e5530380de0a8c05d442580e21092980c0d903a94bfe1a781d28e2b)) (q (ReplayFast.packedGroup 6 0x1226246848927793f2606e80d9014e0a9c7e98fcf26fe118c22f8fd51f9217ac34352879be2118c2308df91bea1bf49e8525d88c220621c4c0d5054e08c49958349250e402a123c005052e079c81b82471ef6441c1c4818b0322067c7a88f8924ba1c8c3bb831b049d497606c8d87006a08c402f8f5704723e2c7b8834f1efa44262bd81da8713091c81b8005220e361c01a8f7b052e079c11882391eae3e2c7b891091ea20e2405280dd1efa017c39187290eee1dc4126826505920cfc0e0816302d60b7c71592c71d913df67c283cf07be3e1c9ce8f7c87133d4411c8f8b04623d5c6c38035052e079c92e805f0e461c9439487770f6e1dc412682652616058c0b580771c560134420820f005616ac2e3811b1efa13241c4525d9ea208c47ab8d87006a0a5c0f3806726764d640b1925ca6b34b1c16f8ec8a68b00ac089533b9ea2361c01a829703ce019c715816b24bb4eac132930b079e1db43b5872f103201ec22d842b091212b47c25109a6ba3dc2883c0d504624abc7ab5101a6963b22123c005206e091c06a80d901ba49746f18fc1220e059c978910103ce0a5c9d5826526b2405411c935f22114bc601a83df0872017c960d2a500f54976006829703ce019c17a824f0ef61df492c8727247e1dc439d823105be49749ea800301ca017c960933b25e23b449ad8f2ea6773e4c9ad901ea58339049ad8ea6a4bb4cec9b68d7502ce3b42123c005052e079c81b823124ba065c0068247202a43141a792bf2582058c9a28de2a64f1f8c24d525d800a08e4118829703ce019c81b925d264e405488490c51bc600d49ae8fc102ce4eac132820f0b8e4404985876f0eda1dac393872f1032017c03d845b079e0f7c21584ad220d4d761a782e6a69b05a49a2d3ab04ca0b3a993d037000a08c492e829703ce019c17a824f0ef61df492c92bd0e4e48fc3b8873b0e6a0b7c22d9327268a4d349b693d50006017c978935ca6e703ac97692c6a6db058c9638da502ce3e4a9a6c45b1aea3b4401a81670386017c03d8567091a0f3c21584ab1e5d4d1699d93d50006039402f8d5b1c820f3c03d81c30856123c2b384ab1d4d4c9e00281e705be40dc118925d264e0ebc9588f3584723cd478982f10daa3cc2993d25703464b741a792ffa7524afa96ed2dd1bad4afe0d192fea4af35d492b8e16a4bb49749579014a4bb0a5c0f3806705ea093c3bd877d24b21c9c91f87710f4e1cec16f932724ba4d149ea814901c2000c02f934d067e4afc9aec3cf08b63e4c0e18567091a12c480f534d85ea4d34191854925723f429a2c16324b63e4c0b28e5501d6011c9a2808ca4bb014c22d806b034602ec154935d02c64f5400180e500be0f3c0c0845b1d5e118c92e8ea6a6bb068c92d92ff20154c9e17a8ee524b60a040b193431da24c2e0e0833f059d4b7692b8e82a55f496c140804926d9462633b86fea0b74c2c82d5055a0aa1cea7f4cfe9058d41ae2cc85c8a0d306bc1538349066541960c681951da1416e0d2834d054e0a5c0f3819501ce4e0c3ae5055858e49647f4c265049934ee1a78f708eb30aa4165424b80a64c9a123c197032a3c7a006c197031a3f02002d0371eb634ec81880051b5e00d405f800d054e1d649578fa1031a4b74125829b20da0b3405380dd20ca3fa402f88670e461ca413782470eae1dc40a28149038603a42b491769fd30f3c1f183df07b241ac82a905b06c617ac1e3424ba06e3d6c81880051b5e00349578fa125ba06343ac82a7017e00d403293591fd2092c05180dd20ca41a402f87230e4a1ca440c872f0ee201ec24581c2a0d302fc01a83cf23120f8c1ef83d91cca41ac82a905b01ca01442e3836320d20e94396842b00f5092e81b824b00194b761a49046a55f40dc829800ca0d31d5c0328819028a118c23082f320da4dcc8345053869a217615392928eb3058c0b38fa101b20d343a2c1a503a500360028daf017e00d48188f5b206e414c14c82f5032e21749ac800d0eb23fa4396872300f201ec02f826508560f3c3a28e652312419495780dd1f424d340e1833f0ace0b1c05c84aaa55f40c48298299000a36bc05f885d26b23fa401a8f5b001a1c8c02f872d00f601e413287451cca462483283cf085640dc06c92af01720ebc16352af81b212b28c4c04d07be4d7482a4745801a1d1407292570222077c1bd820d00a2415242ecf5b000a36bc81b816302ce3e8406c9047069e074c05a9188875f0d3c9589334800b40dc06a800504970a9c9579046800b092c8188f5b20a600147ad9031075e3e8482982990496031c17a934d067e06343ac81c3001a1c8c81b80d500ca017c42e92bf1fd121761e7856703c6093c92c873b08b612342589064875f092c81b80d520623d6c42e81811cca0ebc8299223854e1c4e1a682cc875f039496e8870849740dc06a9047279a40dc06a81631eb621747d081651cca011c0458265011a031c0c6925b1fd200e481881e300ca414c14c82f504961dec92c87270e76017c1d780e126890ebe1e7845b20621c4c1ac83af2362416a42ed037208e40c47ad834f10ba419406593d32446414a9e9d25b1fd2078c032829905ea065c127877b24b21c9c9e9485d8b0221729e9d25b1fd200e406a873b00be4f4c832846120ce4d04834400580060014438400d85ea0a643ab877727aa003412752dd83be) (q (ReplayFast.packedGroup 6 0xa9c2fb813b1e263e841a486fd067517de22d9065054e3b449bf80e71f6a0d2419c856505e6385a074c54924fa1524074800d052e079c74681b505ea093c3be923f0f4e3c7c09d8f31252e028c19f83230dd615c42ad85010292058c0b38d75008e149c04645f58bea17dc35240e9a46200340f38e8d048e03a416f909081d3079c14b8e8d05ea093c3be923f001a091c22d85391c820cfc78f813b03723cbc6968fa110e2052422f82a901d23cac75480d51aea1dfc13791769d53015c05d806b1d5235d278fc2df1da13aae37585649d1b3f0409d8f1e9c830a5c0f382f5048e093c22d877d0f4e0c8c16f86eb1e6215c42b14e178a024cf22a4c1e7052e15241738e8c9a773f3c2308fd08a933a3469d833f0692003472082f5048e385c12780b503621df43d383230a921bac22d93c51d553a36741813d1f691526072813d267a15247e84e419d1a04f47e04e1780a6091c22d8131004a005c070934710e203540b180bb0586022a69dcd3b1da204f470b4d3b827204ec72043af8ef2001481b83af201638ac82a8f851a763fd406c80b5016e06940d181a71ef63b247c4901f1f0e11ac2c184b107da3e0a82ad00b1c5634ec82a8f7b034a3fd282acd3b1fea036405a81a71f12118480f81a31d91407e14b81e700ce066c82a500b82724402754d2c30efd0ebe81b80050ef23aa480583ae8b5316a4352500b9d5203641a681a51de50ebe1d780d9258a3fd27f4d2bd1fd13fd606c8ef29f433cbc2318f36875f0d3c1d790c49d5303647d08ea91fea068c805834d26e1402e75490c503ce402c96e4ea99f4203641a7901f034a076c2c181351d5204e4798501f869e03649b881e70346407c07281391e3e3cc4438858302c6075a80fce8d05be385a755ce8d1d5e3aac0cb846f048d3e8606c92231f413fd67fa8f129f433e840f390c525ba3e84862900b83ce0a5c9998e83034604c4072801726913fd609c8e829f4303641a78fa1034a4de27d0c34f01b20a5c0f38ff51f423a349a68de29f430d3c06c82f5049e49647d0925703464bfa7d0c06702723e84753816326f6075a7fac34f01b23fd4946901f1d1a04e48058f1ea03f0a5c0f382f5032e091c127845b0efa48fc80f905b0346069c848cf2f08c23cca82dc06b03a602ec0299342a03f04e41188e549feb036405a93849f43039c09c88711d193bce0c181d28ef300143bc8fa1027a04ec732927d1de50db61b7836d0d491de6823935d206d0e2603382992471091e033829905ea1de2002d037000a091c1c480c7017e3eac6de82311fea061492d500b830a4afa1c4c247000a40dc05f8389220e361a7bec04727311d762c184a88713091c05f80cb018e02f40029037071236746f8875d1efa378c0d2834d256a416c6ba4f7d85be4ac46ba475d9ab603943ae8de3069a0a9c7e4475d83ce21c40b182df24ae4afc96e4389848e032c0638005206e1d741188389245a0604140900b1efa407a7c9d33521893df61a7858103ad1d7612390371efa1d721c4c3891f253df606580c71efa3f3c834cfb5202b0a9c7e9c3491f913df605e92229dcb0da41d1475d848e031c00281e70126025481b8ee51f82390417a80e50eba058c92d82311f253b9600281e7048e024c04a80bd206e08c477290c51d06402c17a80e524b6058c3ae4ee59efa0394772838920293b960f382df10e2058c92d92bf1dc93df61c48e549e6b11cc1e34489907a1ffc2844247800a40dc1238f350912421a163c2a701b20d341634f7189721422244c2a71eca0d2411882391fea426c9468fc91b7a425401a84891ce601347be92f12126171c107821304ca00bc43383cf074e137c84b448986920a9c1188ff5251a36f401a823921363f2484a8f6502d24bc484980510b8e12247808f711fa61d6c91e923f1f561c9c3b68733031a017c0e1848f00f512261188ff50472426c1a482a7251a36f47e490951eca05a497890930b8e01440328195043a3f4c7d5848904ca083a7e9c2a7034a0ccc7c5d1c504253df61a4816302ce3eac06c87449ee34e6c8348fab05e64d4279ac247210e091c8488005206e08c411c8ff521363cd402682df26e63c0279acff5071236f47b28197053a0194739816905be3c0479a80d901ba3eac84a92f1212601442e3848904ca3df410881c3005615a495c9098891300d443380790912495279acf651fea0e246de8e7302d2019479a8fab1ee209949858f7d82d2039401a80650ede1db43b587270e921cbc40c805f022201ec24482d70cb60dec21e87d70f213dc601a886700f20f3c396873310321dc422d8489038642542b384b09e6b0d3c0d19378871303549574247800a40dc0f38297048e0a9c1c48f351b0e00d411882391eae3e2c7b883491f923df402f87230eee3f4a7e4c0dd05993cd61c482a704623d5c7b8834925190e261538389031a3cd47da871381b21c4a79ac349071206540c581351e690e2614b81e700ce0e2411882391f92375c80590eb006a4a1c05380d901ba3ed4873816725e24eac869826500a2171c108802f21b61cf48df87270856017c1e783a4a1b7118c22f90ed21b617ac96dc3eb078d4b1e0b381c0a50f0a9c16682a7069a3ed40b392db27553f267e48349054e019c3f38fd5a57a3f4e7e9824c9f934f3406e80a706920a9c9438fc902ce4eac7e9c2650591) (ReplayFast.packedGroup 6 0x38f41a48e389c23220c01280150226027c054806f00da0d2c0ea805d119613cca0f8e10a82f505c16c87910fda506aa0fce8f05be399aa0dd223121d505e0128015022602ac0139241281a505ca0d4e039c0635140b38e04a83b503405580272482506ea0d94189c23382c708541b80de01b416c87892836382c09282df131a050c7104e0b9c160bd4701541b8f2a498c17c8143131a47ce35d91f2a83301b445182d902861e247018e2124c60b7c17c5417804a005408980a9013e148c0ea941705b21e443f692231325505e055802724820b643c887ed244622740dd8e451c6a1b5411c8e46a82b1334a09c2d928231e4c3f752ed80d6009400a806d25da0622a07c015004e0832760cf8705be380c760816b1acd503605480250261502e08f82e2a813178c3524f8780d601b47a38e2102d635f27a4c6e51f0d388e035806f00da35fc7a4816b1c45501e18e89c0a80b005401382129f833f0431c495fa7fe1b1a4aec95f276a2572a00c6e5106d4fd64f486551201389e4ed865113d13666035806d1b32389a7a6c6af280136669fa8e3d02d23662713ce271e994c2e1af930aa80701ac0368f4b1b0205ac712540185c61b2c9ffc71f10b54ff629e850aa7f700d402f92a510914fe638e84cc9b1305ac0b28d88a7ef02ac04f82caa12b42542654e279c4e05ac6c153f582ca059c6aa4da182d236829f9c2a527d14fc6025808ea7df1a3434a84e8a43b1b7c32a866124394fb60fc81fb0d494fae033828f0fcd4fa60f58226a7cf158c9f2c0a3095d4f8e06e84aea5b70d8c96d53e18bba0ee29efc0e70e294f76034846710314f6e120904ea7b30a740cf873ca7af035413e808ea7ab06ac1818158a7a71ac437853d181b2069405d53bd81b24eee0d380baa75712041e553a985460b2a9cdc47309594e66151827b270b07b412e537f834a0a9c1a68332a6f7185461753798c1e1824615486f90de213a9b9c58b0b794dc6218842d1aad4db6942915c8e6b1cd41da5275a4ea142a9afc1391e1100463e88010a6bb0b9c36d535b806a10c403d4f2787be3c9a9acc04d02314d3e2fc8226a69b48fc399807aa69306540738144a68f4b4c24b5343902e218a99ec06f055a02ea99dc64923754cd607180e71a8d4cce2ba818503b14c6607c879aa6171c3439252ff80a24b762e38212a58b0b14041828683c70a3c0f1826704994afe0d492af81e604c21d5c47907554a3e0d58303055a0cca946c639061e091418342cf81aa023a164c2cf014a0b22944d1d90f5d4a1e0c18352a4af0c7492ad15d22ce1e3278fc30f1e3d48e610f9040a45b16242dc5223896e1332413c8271035440625b9100a20f205c43b51018de613343f48874822f047400b8116a1db120c34350eb81ae12ba1d5c36b078d0e861d0801b0755436e06b808ea18b012c22690b186ca0e8a84dc6d70d32172a84cc79305ad42563f68862a12714f42b64f018ca23c0217dc31505f5424642288310c750d9e34f85cb0b9201441b383a2a0d30e6c2e747a18f42476416c506584b20c3282dc5990c8d41560e78352a06f0e542e450318b3a00c280fc53d0a19402e03280691da212e43ff87e909993fd635486ca9fd3125c1c287b70fb53f5642886ca9fa716742cd80309fa34a241a24fcf821a05c27e0c83110893ed618783449f57498c3b04fa184b219227c4c6e90d161b2a7c3c86124c60bf27c2c259060d3e0e0f6825e9e0301a40338f009ef71c0c3808307055e120c3414f37a50a1b2a799c06500c606f40b74f31a5463cae78987fe9e3f06dc1a94f1390a61b2a780c58b0c753b4625c850e9d930ab418192709d5301ac06980ba9d1b005c1064e7386c60fa48d84e4183824eec03c4e2b8096023270bc04d042534ee39787be9a5b069c06d9318974b05ac03c47a78b3e191a3bec0c3086a0104926477980760f541db8735a622017a2fbd0b107aa42b22a4cdf90bba37aa1d7c2a908ee1a0a191c0f32565091e28d9160836b171c29283a880b70a5c0f3928e801b0314020843900f9001681b8005001a40c402d8fab027a04ec739927d1e0103a605c84ac80b7421c1a7823921360bc436a9096801b001402d8005075e00347a8813d027638ac93e8ec8801b0ebc3bc8005206e1524074800d256a0a9c834813b1fa63c4a006d037000a1de41d780e90a920c8c006927d03690036918800d01ba0a5c0f38e8d05ea091c127845b257a1cd478f813b1e623ccc237846b1e6e3cac154885507da01ac2568d75085600d40b3807a86470ebc0069037000a1de407485490bee06c47468f1f027606c4798857703ce0a5c05a8fc905ea093c3be87a7247e06c405780a9067e0c8c18586eb0ab6140499e814901c2059c0dd8d75174a011c32688718b4e4d3a2fbd23108ea003414b81e71d1a0bd4127877d247e1e9c78f813b1e6215dc2fb86eb064606e40a4877f8a0215722fbc57708ea158a074c29703ce019c07482a70bee028c0c581af036621c409d8f1321221dfa438c2a700ce34ec7da877f8fce0d247f445f781d215242fb9231054e0a5c0f3806720ca21c409d8f1321221dfa438c2a7052e079c0338d3b1f6a1dfe3f383491fa917de2a492bb01d20a9c14b81e700ce41942fb87e7257a0934132887102761dfc789487183ce0a5c03387e7257a093413282a71f6a1dfe1a482c88bef)))) (q (q (ReplayFast.packedGroup 6 0x1bc1438289056e07f494182d6914740bc823863520a1227610f904e910b22243038885113a1b644f1861113e52276442860701562474444940d015a02a44f186110c2627cc4a386bd2326268419e89f9139a158c2a088be910b2474444940d015602a444286bf0d820cf40558027248202b4038806f13e627e47c98617063a276c84193b513d21a1431a90ce910b181c002888900d601bc36c89f30d5e0a24441c1fd1c460b5a137c6bf0db10016002891c84db1fc4275400591125034137852f04da001447b88850db6240444188fc910b23040358025002a01b4277811511ea221408381250afe380a441c62f015a02ac05486bf0d7a23ec344833d1206198418e90ce800b2224297940d000a236444e88e7049201bc44181251dfd227646c80710052005403793b51202238c36d84ef09e6234c44188cb074e04941bf8f0e800b222429780ad015201b400285010286227436d86bd120215947bb88a30492266c2a389ec914701bc0368f5e913b009400a84ef022a15fca014005911250ac297940d00e201bc036889d1152092400288f912021b6c27784f300e201bc9da940d00d600a400a83a70a5a148c2be898d12ae228c0928d72920302b4055807100de1a6435f86bd283523e629189b4915302ac0548025002a01bc841833d0a561af436d857f022a23e244ec523061e50ac29794070d7a366436d85790e05178e083922284db09b44f945038c3e1722139c6b90b1e45ca137c26d13e622a413785030a661b9447b899312d609cc2f184b90a5226322f1c06b00da3b1c43181b70fda062407f84cc8a0709bc45488890a0614942f188d88a0722a446c826f1152222428185e3815a02a4036898d0aba50b2281c88900d600a400a942511ee25ac71c893b0a4e254c03b837b0746374a137c8a9111202b404f806b005200541378525284a14a447b899311b225ac2938e39074612ac4a9893b00ee0dec2478de884df22a4444826f0a062634a15807100da01bc00285050152027c036899311b24bac44e4503931a23dc037806d049223640a18f5e84df2224a15940d0a064fd413789b9120201c40378249210e09242828f4884df02ac038806b00de009c03688fd136a0014282826e8a0714d444488a9285601c4037806d0c5e4ed4325864d000a256c36c85e311ee5084372898d1332265428186b90b1245ca4adc6bd131a264c29e89a891532224a15940d015a02ac038806b00de01b4a1189c10a7214a44d688a90d7a1bfc09286d90db614cc27b862107f20fdc341862f000a35cc29a895a9ae73c0c6bb842d1ae5256e4ad853b12ad3c0e21884351e49275614b88189383508c444940d015a02a4294855d285e22da45fc06f00da3ddc865831d05ea22fc0928f02935b27544d685411381275629d854713a93666012801502263662454c8a30a7622a2a17c1251e3150b60a18f76a85702aca14c027248138e636c8025002a009c3118211022a38e41008e4ea847222405580a9013e0754a11542785aa1a92a12c0ad015201c4036869b0d7a158c2904ec7a68615b2137c6e51ebe3604763826f0dd21e9417c82df24823d62a11c2cb06ad36de3f684ca84db09b448048b1881a4562139c65b0a6a22c2136c8890d5e1b94035806f0d9621443c5883705ae09cc1368db6a843196c458541d90a24572a0dc6870c9d50662ae8704a82f38ec71281671aa54bae0ea81bb1e9546a616c8e238f26216c3654d9991f2366417a8e229f0f01ac03782869ebb16e4765c8210f1d3b0e08282d89d8311a49754e55901a1f9a71ece3302ce352a71bc31d066d359e6b38d7d05be360a711c06b00da3b046cc4e118a460752705d1a905ad25c6428895d8f160b5a485c58b0b71222644482ec91f301bc71188f902ce05a471b48f99c4601ac0378d4f02ca3652458c07100de195432c895c911350340558027248222c4976834b069e14cc4444891881a18da444c06b004a00540378027023214d42948287041a22244b888a311f2042c1008e071c920b7c728488991222224485894f8216243e16c8897a8222312448c891112d238608588c4912f0b6416b8897021608044424897840223d2448c6e30f26225c448810b129e238447a48918f261b8c448888511c3196c37448dd881a142244bc7910fda01c403588dd112e224444284b90402133c72a84351a9523763c887ed0f121e54037806d1c1625ac462c4b9099922c605580272482503470888c511ba149401280150226027c05481051112228c0a188b1121e238427781d51f0d22c600a802700da3b1410f8231047222c47618ecb0c3a084a487c06d1eba238616f82311085237629288831c7a2364092852b11b2237405680a911c2157429d8f3c918b009400a8113281a01bc036890f118a220c16c87890f2a382c46c4e3d89e20174465490f9c2214940128015022602ac0139241281a243ca0c8888921f009400a81130156009c920940d00d601b471e890f024a38247018235069e383271ece11004a00540898525283938467088e399c72041408688969c73220c08588d29c233844012801502265034037806d112e242c16c87890f2a25ac705c6bb024a382c1714e11804a005408980ab004e4904a06806f00da505c462888305b21e243c887950fda384471c813b1c160b8c34784cc9c7338d470282df046a) (q (ReplayFast.packedGroup 6 0x90483e8efa9ddb015402990bb1c123bb409e834f1d9942ee02a813b02724f0c1a78e5c8ff714a43fd50839f263be42788057114a121c1ff837712f21b4c00f80130232014c11c823520fa3c2c70e834f027a3b6283ec01f0026046483e8055027239aa83ec01f002604640108f41235a084c09c82311cb53d06092915492f31b6435386bf1e8246fc83e89790bb243ea4bcc979132e12dc09290829df301747c984f700a64ca405980af00aa42ec9758ef8a177014c0098021043e250c35f91ad1282084c10282391dd53e4e452848700ae014ca158f9308061b5c4468f411272049479e4f93a856015402990bb111a3e4ca1293291ded42ee31186211f263bfca0d4f93a85a015400980212176084c9fa8f9328423fb29fac231046a4fd41a78ffea867042c26854318c423bfaa16c2e7217550ae02e88b2a84b1874a11477986b61de27f3cfe7047640d2a11c21f13bd501e76582d6914b22941739406a7eb014c7d2cee902763e527c9c05500a63d7e77b813b1f4922969fa8f41280e229402a80530026008436b8f5f20de3bdc7c9821328363fb409d8fa528430d3c11d903a9f2702cc0508f92a83701540098021042622ac1028fec9e8302cc0578f409f27188c2584f5fa80e4fd44528f5f00a63ce405980af002600842b186bd046a08c436b90b920420d3c1098fd70c3a04ec77f4f5fa80e4fd44528f5e9e1308d47844f5f9f2602cc0578f5f1e821b5a7afc0130042188c10980b3015e158c7af940d846a08c47ff53f5914a0154009802120ee08e41189153204e084c31193f4938b087c4e25407914a42ea9fac0b3014212c48a45155843e265a85dc0b3015e43d436d8f418d7a158a452c0b3015e22942b18f409f5b3eb409d813d1c1d3eb671d81391d9d3e9e00f801302313d068aa88b3015e02847d686d50da63d040ed8f9321753d064598fad0daa01540298fa71e823be27d6d1551f59477e09d8fba9f4f04ec7d34f4180a63d028aac8a5015e02cc2b188b323be13c483e805322aa3d0611c8f40a2ab229405780b30ac622cc8ef84f120fa04e400f8013023244f611c8ebaa0fb0154029801f00263be409c81191cd1418689e907b20c2175483e513da2aa44f42eb913ea2ab17642ee9154a3bf1b541fc90f0a37f015c8704879862e20fc1a187b310f138663c582d8927f24fc44681bf123d263e09d813d1c3125764c781bf124522968df86d512ba229435e80b30142477c25890baa653049449c50bb802600849948213235a0154029805d1286087c8398ef5048204ec81c834f2175477e35e8055002600844468f932652084ca0391ad20e63bfe10f88ae914b02cc0508eff23be4fd445281bd10fe12c444680570046004ca03913507aa448429985350745501e02b805507b608e482e53f5837e017449f51df923e01744454eff815e02840ed80b3096242ea4aed1bf0daa13c477f83f312b93f7e05880a105993e6611c82411f313e9e02a8e0d9f4e08e47ef495d9dfe0b9c7af895c92e714a40ea495d92ba25ca4bac32906a925ce00f80130232014c4c78973114a042c0928e0d048238724aec9750ad625744094975803e004c08c81fd27ea477c0858974a7eb07f402a823127e9233e3fd88ce9ebf1af405980af1ebe0d24a01c55d0e0525d60fe82050ba225d29face6b1c9208f472e53c380aa391c11c8e34a6df39ec11c8e5ca3bf08142e888aaa21b042ca098f02a17701547d182391fb1420e27591df09953bfe05880a100aa014c8418eff20e63cec11a90bb059a0d2416f910c9dff1af48d69329016602c405780a100aa090411c90712072157416682cb04f63bfc34185112769420e841932980aa4ca411f8feb84723faa994c05520e608c481251bf8d7a02cc05880af0142015c02a86d926520fdc1fc90d521e24374824855d046a08c401d90a5201a0b2c140827b1bb2422403182970a52144428981d521ce3dcc7db843508ca46fa994d32909ed4cbe788813b1f654ca605980af014212c487892eb8a4a1572941c23504623fe28d6c05700aa42c62cb8600a10f015c11a90a0a107004c01082129f5b43c47c9c0b3014212c27bbc4b71e06477c8e94f5f8166149c9f14f038216488a77fd1ed0d7a0d2436c4e398e521f0c1ec83b5000e017a4f1c0c5033205a428293a7265e278a711c01b004600a401784c509c5380e3dc87cc878f46b41e34de989020f1a327c59f0c9d36662f993e89aef3eb411a8fa895a702dc05381da93f3029c05286fd0d1127b622689e986ca10824f1c0e502d2051a4e6c29501861cf24e0c51b0f3526d690d9240935b14140a549a9833a1f9a4d0c3730d49266e28e9180933303dc0984781849a1e043d48668932b0e7c02685ce932711f431f83730845263642288310c6d25ae3d188030a152006418880092b7256c506810b15a5256e082810d14b5233e43f810d11251fee082810b119d05be3fd816e92af1b0437f495388024dbc202494786fe24ee48e84cf0d2a16f476582d8923b1fbc481c79305b524062c585b691fb1a3ca0a48fb834a4cf2281c5970a0523e62e585c900a242c247bc59904a6192247ac8450faa110a473c53d0a11238e044828691b30e2c1cc803091a7005c99448cb862e0d12460c04b012122a6038806f2785221644288a9000922fe82183d5208922a64f1821f00d6) (ReplayFast.packedGroup 6 0x53e637291f4a9ef1fb4411548b88fa0abca78509190c242448f2948aa9eb1b0430254f386e60d942e441fb83f607b42e554f184c600bc2144f2b8d523caca6654ef85b247e437854ed8722140aa75c1a901e6056aa74c1fd29cf0ddc2e751e7a2b2479c91154e581b612c2a71c9710d99528619494a0a9c30c3c0a08308a9bf18742cb94dca84b1874a1254dd8d7e17eaa6dc78905ad53663308c2ea9af198467e54d58cc2326aa69c53d0a8231baa68c10d02162852a67c58f2121180e3018850a99b12e44734cb78a8e32da4ffc10d021627faa65c53d10dd5326068870aa42712dc90954c78036084aa62c0210162098aa61c2c50515530605a81daa97f163c330863ca97b0dfc8e45213821a484aa5dc3910b9d484e3569212a1a343448ae4fd19fa24572a5cc39d296f082c2e754b59606043465354b3834202ea505c10b021a282aa58c5d9244942463709090a95f1b7c41b885124ed52b615182cca9570abc91d828a946706ec51954a9821a529a464d42b1191529e48e84d0a94b50ac49b54a383e60aac13154a18e0a1c0c3609466a93f1af4381549d81da046a0ecc1a103b1526e3288c96a9331b84328858b2121525e36f94958d523cda942d2850d99524e3568f36a8c712dc139543d8dc23cda92bc6b524ad06d602881b48713065c1c44f99819a50f271cc0cb1c7135de7cc8d76939b018c4e6489d8c2222729f3c47527cd46e623191b8a317032c8c5542d8ca2518a8e1c48723854f7e01f942ca6534ca49ef49ad833226b29bdc60926f54e9e06293a6a667069c99953d1854e4f425d2c03d17494bc606292f090d7033c4354867806a219aa48c1f50451517622e945c954706b4551548f835a512aa1ac03d28694dce3289372a69f0acc9a7548d862e20fa9b2c1b326c9212605f8848938306b44e04247835a091a8eac64123a945c61559170a9171a54287548980ca019c17e54878906521615780ba9ffb08c411a8ffca90711fc7395481a3b60b62a3fc6df0dc626faa3ec69d060d1c7638e9162a8f7479428754798c3a1b5c2fe85fb056211fc73985cd28ef07ac92054758d661bbaa39c3290e01080e30682030cb248b2a38c2a5045551be0158017042551b60f58228a8d710849da54698b32172aa33c47d055e190c3415465809a046aa31c38126e53d566d08d0f0cae318a6d0c6530ca2316a6c5cd8b1b423d529bcca8d14a20e04530525381ba03642c251c387b2444285dc30d04f6470a616d253217530a661693791851270607d89c0a8c307b4108545f818a118c92652258d524894377545d86ba10b4207545b861a0cf26f4c5eb1bd151662be945788a212a27fdc0fb0a3e1e6a7f3cfe7046a3fea551c47b0a3a1582340c201040a2a8a33fc67f01721a02a2ac2590505514e03280e7032a48daa28c35b08be10e4020800d249a1cc409187c1076916de32b85b6a87b05aca1e544f89b613faa26c4b90995511e42884b9288d459e37791670d954d0e9a1856ea89714740ad544982d639060608e40a88f1eac2655445898e1a926c5c16b02ca362aa21c57d0961510622284aca87f0674273812ca87b09c403c5111a2220f7c1f09134a22344441f19116a8770d2417354398e5e01e27fdc2311ff550d60b59434a86f019c0f3870ca86b030403d49e3808a278aa16c27100f950962cb85c8a84714b425847198e321262a10c4fb0a5613f29fad0d10d8d4f8686f83d921dd4f7e88983e122754ca61ea83db2249494e1ec83db229546fe76585be90df21bc93b51ad8d7a1b5a868ce1910a142ee89883e32275421e297815a83d307a438b50838d8e1c5c42740098f861f043a8873d001204b27e6c58b0ca216e27d7c5970b953e4e316862b0b2e173a7a7c5890b6d180e3c582dc8bff180c34c85fe9e83063c7a34f0f9e1e04ec7d84dd580f637526cdc3d521a936166c28f4f02d2366a6c2c16b02ca3612796c6cd138b1c748e4497986020b524aec6a90ddd25061a581da927f0d7c2074929832a4f7a48fc20505ad229610386590b7d21f605780a103b63bb2090c8a51f2625e448f86d5024202c4050805700aa0f6482282cd210d048609088b28e371c6c16c412192f23e4c48f86d50242188402a805310fa248c4948125043e3bba43ec0af0142076c02a805310fa25740df8125138a3bba43ec05500a63e6c7a08ece824302bc4bc80a103b63e4c48f86d5114a015c02a805310fa24fc7d98f9b1d9e3eec22f82df019604840928faf26ca3efc14f925327c1247e0578979014222cc0ed8f9300aa3cb47e6813b0272420c278891f2786137c4a082dd0f161eb41a382b7048235da841cfcd116604e409d80af12f202840ed801f002604649e14fcd9e5a02bc4bc80a11166076c7c9805500a63f3476c82391d993f3602a8053003e004c49f813d09e2046470e82391c113cb60578979014222cc0ed88a500ae014c1f183d91e5a04ec7e6507d8d7a1b624a0c1fd040a17444a047b78076017c1c287b70e4925e64bc88b29ddb014c7d649799f2625e436a88a51dda41f41ec83df00ae014c78890d10272137c740507d9f263bb427889449ddb25e47768f9309ee1884a114ef987b20f7c8684eed9f2625e436a805500a6007c0098eef0272046472f49799f262294243805700aa014c00f80131df213c41ff837712f21b4c08c90831dda))) (q (ReplayFast.packedGroup 6 0xa8c1aa40758a6a01d2204c4b9081a07fe1bd848f099610f43ea87ea80eb01d421f88f50dd63194ad095bb106e218c37488130fae1fb43c98949183e33b44dd8b4918a20dec247909509a247249a1856b087a12ec25e810f032610242a781ff10112526ad086e90f26218c40187ed02c631a425c82f3099a555c081810f06f60de44a48b15186645e48b6853f8a7e32160a2875b03ff1c3c0ff82d698cb3094acf9591283930e6370936c984b1b8c3578cde981b1b8c9b64b318d5e32aa47acd0519b62c649b6443f8a6623d4af98c25181a2cc4621848f191232144318c43194610343eb843f00e61ba43c99343036e0b5cade826b01fe42440a08188984b57cc642936c91eb57cc642936d192101d62998c8d00ea3092332c5451c8101d684c8d032b42218c37488610fae1fb440b8793105a30e460f8ced13762d246288cf506f6123c84a84d111ea15ac21e8695097612f4087807508ce151416b81ff04d61c3c31c86650e7930e6430916510c6200caf58c652bde30e4af88c3298cb3194636863b0d6a14f498f86330ddd340e84c95f52b56567c3548cdf89721b2c428878b0f56211c16b944d0b0e53a2612c533191a058c58c8c2499574844a264c25a1320bcc43187d70fda200cafa8c57184a34244e795df19be340caf6837b0d6a45e48b9840d088257740cc85950b2600f40818711828a48fc3884c8da1323234af98cab191652546444cababe632aa8e6d1cd0d9532aeafa8ca3188656b465555f5a1324db2af9d5f30cb6194c59655f3987e195458b4c8da1323244646936cabe31034a6655ef86f6555aaf6cc572bbe337c8b68d02abd72d3c7688c6d081a3482af4c4b922d9579e00c802f074556463d588370dc61a4c37095e709954ff60fe85d099b71b8c3708cda9e57103479550998dc25642629d0991f112d3e25c93fc96332d3c329865516312d3e629865b169d323661e86531919579e626837b183557966508655165d578e84c87ee990b1b8c3708c84abc31abc17055df99be12e464855dd899e3242aedd42b111957660158118abaf570418355d5a09608d485355d38d521aaaae8c5410a7a32c2ab3c6bd065256bc8f684830aba02a4ab34811a54614ec40855cf884a573623d847d2a89572e25f91d2ab930c24185806f2b81571e036806f061557162419198928b50ac4a255c38dc633aaae0c2d105a600c2adac30b061201bc34e95b4aa5354a4ad755bd85b256f48ec868b106956fe1948352ab7b0b648d491d9106a56ee37186e119d956e629d917897c71b8c3708be29f13216c7c455b78546097aab3c1ad2acd56d619491dd061656ce1578700ab6302e42ae51d5860e475435255af86521c0aad6c40d0c7556aead586530caa2c8aad5cb610cb6319aad4c1fd05b5569e29d881122b15626ac486530caa2c7a9e9c48f18394a362c78661251a4f4aad2cceb0caa2d1aad1cd1d0caa2d8aad0d5a10ca6195459055a196be196c632559fab12194c627559d839a0d52a3ac54728e9566ea9685ccab3318042fe9597890246c2ab3c0b50366477231dc6e110c2479442288310a7a407c47381410d2a1a3c31d91ff048a559aacac0ff2351564e8d3820caa2b12fca8a55918dbe1b8c677558f84020b5aaabc6e32aad56362358778ab171504907558998c6196c5ae55878ffe1fd48e9558586ca109aaa9c7f50ffd5286a509552ab07343c32c8b5cab03195c431557f840e382aabec1bb02d955ee25f8508aa1f14f4a875531820a06e4a985579aa822d22abbc2ed06a555d629e9558aae71ad4ab755718b461a9265dc5470a7a32eaab7c31723fd55b6247856aaad708d482446ab8d561ab466555698282559e187830aaacb1a841835563820a54fea408170a9c3013c1d24db7a2ca20fa649d4e124152cae649951b165531ee8ac8c7a920312fc63d482faa7e20bcaac4823920236dc411556182fe0a22aafc3812129557602883a6aab7195443155598cc21ac43775557897242527eac8471fa932d62a38cb491fb042c47e551b840e546aaaac0d30115554e194947ca827504c26855518a821bba818c6b90e2d0e762e885cb073a40c2aa7c1bf26854a6e3d9929aaa9b12dca0a451f8a3e1a92aa3d54710c528060858a00aa97081caa4c97122b9551e3f68f02aa8b1af437f45bda80e16f2aa1c0490121550610382d693430dc44d0553d8ca254f2a9fc58f0cc218da62ccc590cb2195c58e4c5996aa196c62c553d8caa194c58d553b90c61f5c2205539821a23f2a9bc0490119240e4818824aa6b0adc1415533843e0dec82148fd91fa46a2a98c3170e3554be06b808caa5b07f416b552b840a48b2a94c69d2381549e2388422aa4b1e443c987ed0dd21a4c26754cf8ca6533aa91c36b08f2108aa3ed47d0e05548618b8c8aaa3f0c34a8ec3070356056aa8dc6e10b1619448d585b8810f021c143498d8dc2162c328898caa33043480555178d7e181253fc1bd037229fa301c6030d9554562a38508946728cc55e5513816e0ceaa88c1bd1421543e2a08cac9e271aa47894fd1862e3f427c9cf930ba154361518262aa1700ac0168263017210a2a78c0b5016e53c2a84c1ab0671541e016801b023154168ac8c78aa0712dc41e550182160b6293dc10b24f553fe35a83170de1420e370858f0d56420aa7ec4b7196153ee36085970c09) (q (ReplayFast.packedGroup 6 0x2c422dec2d70c0e3d7221ec4090fee01d466d843d0fae207c50c898d0d2228741be8529168a081c2de4a1d987e14946264a198a662f4240fc6e3103e263641a91d9131a123caa79541143d2636aa08b1c903f55fc58647d78a66302221ec4090fee01d466d86e1087a1f5c50c898d091e0df441a954f103e4dcc103852914392866370883523b2207c521837d26e6081c2998b0a8faf01d43fb8409087a14cc2948c04887b1b8466d843d0fae2634247837d081a4b624c6c6e1106a476450c88370f5a06fc76389478a723ed4a4f47d7887a1b8466d8861106a47948ec8947081a45644c6865f2a8a14e43708ec7037e28fa21eca410dc2336c43188350fae4764521848f06fa103421e4a43aa822c22520c533176910263fb8408945f153c58d4947aa822c3a204c07519b614a44a38409145e30646708a751896123c370954e8813336c3718a411656290c204848f2a9e2a2a521c94f14852cae4a78a4c94832f045db840917e5251e66d8b2b145e290460d8a79168a042c103894694831b845ae8a41091e553c50e8207190929065a78a4096bb2d3c5254a2f945e2f8c5a7c10b23e92cae66d86e30972557c65547f792921fda592c6bd26b91fde3fb807519b614a467586e116bd1fde03a8cdb0dc6337c59591ad09e21fdc5ae87f110c11fde3fb86e319b610345a78861106e20d48f2881323b24564592954118e52ef625f95b8969f1b8c66d8bcf1796162c58bc4bf25dd1fde61f8b1717ae1fdc6324b2b8dc6336c30386210a662ef45958bd1165a2d2c52f4b2b8dc633b45958837169e204c5924ced979e546c5854cdf8dc6336c6558cdf2aae218c1c087ed15163c0c6604cdf99b632ac25c8cdb129e555c8bc83810a7629a266dd53d18b132ae25c86e310c620d43f691d9099a042c50cca4d2a822862592ca1b164a06fc29d856c994712fc29d9587254532461b683cc991b0e04a268c89a9ee16fa642d1ab2859320e1c08822977b29245de8b4b162d31ee2e480510419319e31191ac98cb1b84aad4c618d5a3cc2621c0b7095530ee2cb9478986702e41579418984b120c2ae4c1f81ee04ca606c6c10e012f86aa99158979b14ec5374b5f968e29ec5f28b4b837e4a6c3744b4988f61092593d1e50a152c560df8ec680eb14a403a41ff8032576203ac07503fe559c2998535162a2c9cac49099106a1fa443087f1179a33aa593d099164e14cc03a8b150ca62184374916523ca1fc43c98c25169210348ac94cd2b1e2cfa5a4cb33096e2d2435985410dde13a4aac865f075a537c6734b33ab1e2cca593c53300ea07fc5a58b152ace14d484c8b2718ce30fc62686b52b1212e48b9858716bd2c9e29a9589213221848b28b2717c12d2e03a81ff162a14a429985350c461874ab39589213220dc4398c0d183e2d2c60e95ad186d309665495ad190d2d2e24786e90f2620dc409856b184a0decaab8b4a984b534c6544c1f994230c4af78cea981b318c5f0cc6b189e55d462f41ff8a5207fa5dcc48f177109ce2478c0a83ff01d41398535162a14cc0ff8be097f314e4187949e97c30b9c83e4bd7987612f45244bcd96ba12e4266810b152d2d7663b8a5f097b12fc29d91d283ff188c30e9589097a1b84374879303fe2d2eac78b4683ff07fc5e98bc708122ee20ffc6e10dd21e4c5a5840d16ba2d3c59781ff16252d7664d8c2f03ff12e40ff4b4f881a1b84430882d0dd21e4c2c794cf0c6e197c8f6830f22f6099c16b4b4bab1e2c7a25ed5c32b121ba43c9958f16b909ce29484bd04e62c9e29a8b269693563c5a54b278b2e4264ac48b5e84e72d2484c8b150a6614d45938ca919e6562425c82731a352c9e84c95890a662184416883710e62d3c67386b10cc2163c3788639061e09141858141164d2f0e46c85c8969f18ec29e840d2ab252345e14b2790c6200c41b8873169e2c9c5e68be128c62f5a5e6c31729fe1bcc3308cae964f2c9c6418bcd2a4248725a7c63b169e14f4206948d17792d7e374879316a754b42e544bd8a5201d429a958916a61b8430e8b150a66058c17986e90f262d7c03284bd2b1e2d9225ec6e12b1220dc4398c0d0dc21ba43c991f52b1e2c7c5a386b5097212f25afc6e12b12218c4018b5f17f232a25afc6e110c6200c3748793106e21cc30e8c0d2b1e2d7a606d4d529fe2f4a5fccc6b2bd233ca5afcb4f168d2d4e2948b498a6a562458a9099106e347c4398b49291a2fe25a4c53d19d52c66015802f098d25264a481532acd2c5629a8b191a021b843748793139f563c5a849bb814e158a4a4c3292b6923d636f86e11a411bd641b88730de9164e23d84228a7f30e465040758a5214d403a859319e223d425c95bb2b42218c40187ed2aae1334081810f129226ec29f8b21081a456459e453fab765684431880309720ddc41a91d902c60bcc13989cf22da0de48bc80650a7d273e63085970c3e566a4ddc4b92b4214ccadd883523b2218c401816305e6315c4e78b532bda0de48bc819919092526add95a1106a4764ac78b5e91eb14ccadd95a110c6200c6488ca31886103463d45938a6a164cacf8c392b3e2d143f5cf890f26563a388c1ed2b6d164e29a8c250b25165629c87028b2714ccaf98c0c897b1b8c41a91d905ae010c431880322e6165425e454f906a4764ac744bd8dc645e441e916d0332164c0728710887f) (ReplayFast.packedGroup 6 0x337e83382352169336e1b2803099833304722813b1c35333e071812c998304e409e8ed499670ab4131424d8c6a0932656c37108410dd635186a106e932ae15882268d130ad4344492989ce24a2652c3111765327618a83449927432487a86ed21f12dce18b8b72991700dc02f4c4b98964a0c7f14c8581ee1a92640c0a501460ce263fc5990c9a4aac2e54c4b8476312a63bc475095531ce159822698e31aa48b34b73863a2dca629c48f0add2746a698c52937b412c118900e934b27444de853b134931968558235209d316686490a706823ee2515c3111455314e638854718fd287650e8a730a8e299a53eca7d189b14ec5384c4ba50640ca624c2d506d130fe027811896d70c745b54c1b8f3221d260cc0ef01e21a92604c2e70db1301630e86bf0c012fce120823920652f664b8927697af087c8e54bd18daa4352355c6c724ee1aaa5e7c5290a5e166412c86490c9a11f429a842106e20d942e486070b9e008c0178c05179e01c40b1862f17a219e43388bd717e6490405180bd00fe0a1c15b93e301b214cc5ec862318321b5460d81fd04ca30246ec904921124354020805a9837308c67e8c552a66323a60cc69d26b9302660c8c0918bd30662478c2f1813455c94082d697b3181c0fe8cf117b2062407f890105b61e3c3c887750fda13348ab8c9c97b30c042ae947c97a314bc2cc82590c92193423e853508420d942e48023180a46045e780710a662f44a12861f09ea2f625e8c687272202945e8830a97b30ba46788d2318120a1c1549183059a174c05180bd01b22d842b0830b02fa2f62604c07f02fe0c2c8ce8cbb21e930162cc82590c9a192423e842106ca173c5fdc1fd2a912fce1838be38df21a925efc60729c52f6609a8fad21be435cac690f497af19e405d833117892f460a6817f01760aa41434bcf8a5214d412c85990c9a192423e8bbf00e210840118bcb0616053405d82c302fe0a1a5e5c32527912f160a6830a978314d42104bbf80fe0b141434bbd8092023a5dbc47f08052ed68df82d696c30294051833a86eb0dd4ae0460b8c1634625afc4b929f92d76153833a96ab0c5c1a14b4b8d7e13cc90a4b458d66151c25f92750ddd2d063599168967b14bc03a490189722402252c32f2b660c1a24fc4a5093e02ea599c317151d16e6a0385b89657151c428884f0ffa4594649850a963b06dcabb4b1b8d52495258ac6f31e2621d2136c26d109d2c46a03937280eb14cc03a483d837e0494767453f8d6a20f2204c53d1b6e1f9203ac4090a7e01d45888b550dc22c5459a4b11881201d429f8b10962b2904a494b119a1e1b8432a936c881314fc03a84091a252c3e9488494961b034424b4a198cf612122d7c6af1fa914fe03a8a410a7e14a462982071432524c59d453f8a7e14a420495bb106a4764abc8b0d2aae16bc16b4b0dab7620d48ec957909720b5c58a8207167914fe03a8a41081214fc6534b09a822133a458cb270f1116f62de91ac8813102403a8cf9081222c46804a8f8d6612fc2a392750f19290e3d59222947f1034a8a48b1881214a45a8858b0dc2337465c8207097e1aec9ba82d68c77527c3eb855c8c67535c6834409881201d44588529213228fca87863319c2330425f8b0f106e1fcc8e98a8a8c6701d44588529081228fc35a90990a6618eca878633148518ee29a953c8c6718ec41b88730dde18cc5868cc2948732b45a08c810caa551c53a4a3fa13233146728d1116b612fc29d8655106e1fcc8e98a8e916301d44588a430a5214cc51f8b09161f14d462c4b09947e1b7c41a91d90fd22c3c5848c7711c229b2584c6df106e21cc29e883f061e21848f292a31612050403791dd05460d540db8ec6961f55045a24a3f8dbe194441a858b147e18ec5868c7909724c8a51fd1d90b162ccc36f8a3f190d290e458840900ea14a429982f321320cfc0b18a4110c220d48f287e9148633bc6678ca5254614ec7818b1a948720dc3f988350b162c3c5888a42963720d43f488371026488c763856b26a2063406793ce96231fa458884b911c229c458ac6bb10792c4663e95cb14c52c3e2c588351486295629d8cd2948732cc6458a3f8d76540a458c52900ea14d44588cdb081242645fa8a3f1486543c5874a4398ba34445de8cc4947f3394656950f0d6655ba458c0750a6a10242948a3f19b642645218a55116214f458748b1a13221848f28b1116c222c459f4b11a13255fa52accdb1486295429e909919b62c3e41b887329192c3643091e50d664c7c9514a55a1322952521d09914862c3cabf95ad16192c3e5e28bbf0b161acc25f9172947f01d429a84090a5242645f28cf319b628fcab94a559892295429d8b14947f28745a58a3e96171a3c2854b09a54655a43794a4397922f745f38bbd17f52906ac186550ca22d5a51fc53d266128bea4691f905ad287629e854114c918e62c586389217081416b8ecb1215286637186e11689263637186e119d5252637186e119c1207e94482d890031e2c3aa47f7843e17823ebd1ed0906527a204c535081118de23d855c887b200431b4409929201d4204843d0fae14cc64a47d7887a10243fb80750dc21f5c66d881f131a2864299852919012866370848f2a9e218c401840d22b229a24c6ccdb145d207e3708cdb1782218c401881f0a522f7a40fc40d22b22f623ebccdb0a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5405780a112e627249e181bb11a9176e43f86fb04da07744e4805700aa014c35d8125285624c40908541129613c44c284b702163c0c7078d291c2a38243f286d50e2e161c2ed860113c924c637d8125016602bc2b189c900a627ec1768f1890ff09b44e4801f0026046443f89fb125f13c4998487f824227ba37dc92f139109b605980af0ac6272413686fb10fd24be45c9323024121fe0299157264643d237dc0b3015e158c4e489f50df63fd4427916510fe15044cb86f290ff1bec4fa826d016602bc2b180a100a621fc4d28899198207540b188d490ff50ac02b805500a644e483b8f3d1d6e31c458d934308da0ee4071819b02721f0c3a8812c8df727d413680b3015e158c02986fb134604844d2852512ce22640858e1b198202bc05080551132076c085834b283d1bee4e480530a82048479e8eb7027222e2136c9f5003e004c08c80b3015e158c29289a5024209b44d189970df520f698f904c8df703fc9058e1910e509b629289a5016602bc2b1826d016602bc2b181210142015402990f5117241dc79e813b1fb6076c1a78235217909b6359805520ee014c79e80572272139413641dd8df6077443f895f024224bc4e480af0142014c41e492f83ba257c09089a2907b22e40ed82eb1079248e02b805321be139c78b487f939224bc09086bd1262150449141dd8df6077444586c50d4e0bacaca887c83bb26244e481dd10fe227c29d889890ff1a9c4e486cb10b61ecc36286fb015e028402a81bf03b60d1c17582351f35077636286fb00a6007c00985250a52046c0ee887f09f2330243fc87f2a72224a46ac52911a9088611085e093131bec45989890dd6028405781db0d8a02cc029856305d635068ef8f1893131b1437d898905d6350443e88989a831a9caca498993121a9c4e486fb0d96216440b80a1015e076c6a0888b22d23bb6294887e9a831a9c36286cb109e1e54428878b05d63bb407f812505b608c417249898df6028405781db13921b1435380b30aba262436082eb00ae01540298d411e3243848268fbb09ca04ec45785db0b5d262649888bb0d9606fc93c46fb816602bc37d856312be48644ce86c51166014c4c45373880e191a58ed42b1271265e02a805320ee0b7c79e498985da50ba48bc64308451bee4af9219139202cc05789170aba1bec29485130d4e149c3658859102e0284009808d0ada46a44cb88e8922f48644e4895f1312245c29489170a4a1a9c46791a89363050c951499780aa014c0b2816b1acd245e35386c10d96216440b884f0f2a214458e830f0ad615b406789b10dc61fc43ca87fd0f3e1e2c17082e3043e265c48b84bf22b24a8c16c82d705ee13a40f4835f08ca010c14b9452936347c44d84b1d8d4e1b2c42c88170d8a2c742b649898d82257c90c86a713920ca4a3e8705065202cc05880a10d96216440b856d036e0d543ac82590d05257e4e4921912be1a9c36588510f1626249b982d90a4a233a9b9c6a71c0a22648df88d493131a9c2948e051132262493d853312cd381629d8125113d257e4e4921912be2694702854126464d768b188510f563c0c29289849c0b257c4d289c9264614a44e480af0142014c00f80131c0a23524afd2190d4e1b049ae899722aa18444af82e4a6bb4864353916310a2213c3c5879505ca08c416b53438bba52c2136cb1b05be09b48b1531f80a60b7c78c5267818e0704933805ea4334c7c4f789c9015e028400f801302421af490c86d3134a046499189731dd94cce1ea9120934b27244d285410a7a2622998d42b12954c8e45d85411131486635e86bf00aa007c009921912ce455408c88990216399a90cc05500a6486298fc9c900aa014ca1589ef02421af435f894b09e2267490cc541263e48644f2531f80ae01542a084e713ca087c82f494b927215044a548ef9172272405780a100a6007c00988ef1c0b044c0ea81bb020a38124fdc9fb0a82268a977c10d09a14b6670480530472387294dd3f90d8d30162cb805700aa3012944cfa104b255927ccc3950a0538e601e8f98909b117c71c4137826e213231cc6510c714a0e321948aa503030c9ef527581a64cca5d2c0c11749373636f8dcca20f0fd4a2c4ec180d23b0261dc6bf187521360c78cce8e6b0f7c01d805e800704ec71c83d90ea2213400780030e691e362b591070f1949b616282c30175495602791c7022916862d091b0a43b1af437f82b5293d48462978116a41b1b0433e8700a3f3043416c51dd81b649ba252c701055e129418580f902b5474e0e88c9ca37f04148d451ab8972041c26691ef241945ce1a8916d85524ef264ec32d065602ea40fc81f193945a60de856ca2cf34743298c68a2af3a1c09c8f16a16b0a2c14482c304c542ae29e883ea12b01fca615081814a49b2833c64922e21812814c69b0d3a03f27ffc59b071e17227fbc5d10b96166c1d14fd5a47a1c927dac59d0412172a652c0a5298130066528c009ebb06940c44f3184624102789d029046241e213bc54125f1092612482769d1b099c1a14dcd8dc61b945d14cdb80e2336a6e0c1b3061136de6db90811b9a09ac7ff4db79b6e099c1388dc09b6f369c1348ff69a430a8c15486489a230bbc8644c438146310a63fc5990b9631fc681c0510b9133d602093a699df07b41304c7b8d4207bc63d4ced83561e6a670c02b1d19) (ReplayFast.packedGroup 6 0x1bc738806d1c4a571c73e82f51226241c206891893b753f44ed54ff8152027c70881d50a6622dc4dc894f130153f630b801c9c2302a404f85291c2110f62068653087a1422a7bc3e307c23a5aa6bc23904823972a69c6bf0dad533e13582691c9953368f4850e8c9f01c4037864ea98b1a7435085faa78b4f143255111827239f27a2c60707b6444200ec01d13e538f671e8e1e9b2336447a281691c65530e05680a90a4a13bc2ae401d803a530c173401d803a02a4056809f01563c24a6186070156027c1668892a987181ca61888904de2212a61c01d015202b404f80ab0c0e3c2400a806f004e01b4ae3832928b61a7436c83491f0e08347f0c239048208fc7f04e29897e142a6c9c1691b2536166c28e28800b02ac0548005066552de0b381c2a963137c1d3530d90d24c344d65495805e00b416a531f8b2e4c7aa45c6e10ca620da485c651121551e63609570a8c70a2414594c52605516630b91e0a8a700c40ab95c8a8631664016825905a63e849da830d08fa055c210542f80de01c49da542d873e52daa14c25928aa507e144941981aa0232a08c47d2721501e28e9198a7ff017c993d3270e554e9602893a5074d2d36102820116994c4698886faa433196490c53f981060a2a9d9c40108064ecc9efc4531c554f3e0658734a793325c3048c9aa787185c66153b381ae100a53eca07021a295a50eca1d14fa2a1a9d3c59f0c914e4e1028bd88fef1ae43fb5375a09e3c6c16f90cca6bb06849805343834e0684a94517386521f5ca4f91ed22e656fa998c59f0ce21922991c31122b60d0c1229534a2f71b948bd531f927a18121b8c3710a3210a2975c32906a1486610385b897a32f4488e52098c0a486c92151f180324e4a8f0c2050b7130ee8f68c3b2a8942b61ef90aca2db120c8b651df863a1abc30891f127fe49da81ec48308f61e9a6e0c1ad1b81400636086710bf93fc67f88235046240027f8cff1047640f276bc195031a066476b503f85360a5c147903e838b15a40e251cf81920a3c04e51a9aa8a4f1c8f651698a7a25728aac6ad0a76473a89cc16b007a030403c865b2869421e29190869c070d742088e030709436e02490daa1d7472425b91e0a1c70c7417b4ff5897e237228fc51f06193d2e12c830b060e1a8407c948f0c9936067fa8f4b1b013fd60b58d809afb05ac0b28d7c96e32fdc18e8b709fb7064406787429fab19fc34184830e0539161578262961711cc1e5479da2b60c443ce46ef8a7a45948f28b0b0ddd38fe64e87029c5338a46ac4e219c423532342c68527661a1a717cd5f1c5e059c7224e299c7e059c7144e219c42059c71a4d819b2e05946c04f4b82d23d2a7a6cf4d1f97184430b8d0a9e9b344c3068d189e7b18646894f09a85202ea6dac2351b693bb601c805e9dab04ec78b4e15806a01e2096c0e70259382607381469c0b4fb412e4d2988f614744f44c658d8e4824ac74c498a0227ea58dceb307b23a924fdc47b13d127960c7813b24cd2726280815a938b1b1431649a5852648ca4d1c29d10310f161f383c4933b0d7c23283b6932f00d402f495f802e257a4c4c1ad02b125ce0d8813492db019c0328d7e92bf00b41d2494b805e00b462447bb8f761cda1bac375060d25062cb861d0b9524f60f982ab248124c623c836b079924be15492e72305248e23784630ad523be237866e91ab0acc115468d821638622dcd25f0d1a16e245dc45d092d08560288214917311ec21048ab80a2336a44fc44921d522664e28ff491272fcc632488b8a0a3d62443c5dd0bae438a3c3c1a100da036c3c3487f8342056243dd21b045120f62f992da8ff700dc0728165018e051c7ea805e8f8f0f3401782288df711941af83b48b6b03940c6814689d303cca47436181ae11c4224808d003610820eec5990c9104ae3d587c68243267413681dd06c204ac09091ad232214e438184e9024250ac4e4805700aa1bec2b485b5024a139c446943120bd16d602a80531dee3ce480a8f0889d302bc0508940825713a409589c9024a0d8405980af0142076c175888b1f72248c87a81bd1dda1572095c4e9024a22e41b0826d00aa04ac2da832905da180682582df219113a61b0805305da3c5a1b0c26d107a0d8409281dd024214e4381830f139214ec35d942b05c61e5c3c587ab1e0613a449b8525127913a6278896d0ff60b621b0c121139214eca15888d113e13c42948893119e55320f2d411244504ae094812b04da27248b18859102e213c3f8879510a21ff43cf878b10f61aec0ee80b3015e1574702889f0e0656bc37184bf22b20c3c44382d70ad615b442384e908ca0d84af082f70c0207940678297008648da41ec83d116516561878594907b13e441e81250a6623ba41ec26d09f204940ee80b3015e3d3418792eb0e0516d645c85b5110d1bee02b80531daa139c7e546018d5a46a22dac6e50d5a458c428878b0f56149416b889303fa12dca4991c9108e16d41bb85870b9e22aa136c26d133a1804954826c8c0327248b1884f22ca02cc057856300a6180445d81251e324d744d2460180aa150441e86f28bb7167c7d0426d84da27242ed89a302421804998801f002613c408c46018bb622642ed89a3024209b44e48601021624bc4b346018bb6268c0ee8055285624e43008e5f0db218848aa46018bb609b44d18121134a)) (q (ReplayFast.packedGroup 6 0x194067873d0f820f649ce8d5f043e0edc11c835b1ac60fdc6ab539d83e63534aaf8d45035e355414e818b0352351c03292d11aba068c6a480cf07b2117c39e87c11abe4e742ee95791ac94e761db823104720d6c6a58d531ac64e746ab5579aabe35140f98d4d035e06c405b80b50ba617643438d63293e18aaabac3d126c5557e0f98d4d2abe139c6b081b32aa5557e9688d5d2abe3524ab3c0cf08be000aaafc1f31a9a0694aa9c2df1aa9546e1fc8d5ea5a34b446b18d5f07f202dc0519442a8434fb413153ad8b3e190c2fe52d183e608e46a648ef87da2c2a0f9c0b5248207ac0f9880b11de35928c3c46d1ac907ce05180b5248207ac6a5823b1aa20b346a9823b1aa20d3c1a481f31a9123be6a5823f0476358c9d68d509017357c40591871a91202e05a813b1a8a202caaf8d4c901702dcaa995671ac604ec6a28d530daa50846ac80c7031606bc6aa82a10352351c032809d10161f9c406873d0f8206c46b086ed25a223bc3179575079e0fdca8d83b6aaeb35846a3818b016e13f427d85670a4615342828d5b0a621092a10c3f128414b462e985dd25a235628c3c1a3034a35146aa91872ae70b7c6a65553aaa6357aab3c0b5047235348c3955f1a89554e236846308d235646ae8d5b28f30fb48d25187827635246a980a3016a51e406491868773139c1dc5479834a355415081a71ac21bb423781a11a8e01940c580b50e861ea4ab3866ca8b70fe496f5187a30e35420f9c1f31ac6031c6aa818b016e028c05a9477248224f41158d4b003200bc0fb81f51a9e174c2f985f10bda1a946ac8d6508da54d43bc87271aae3bb41e783d91abe357426a942307454eb605185ed0eb21c36116828886e309ec16541f383e608fc0f58d4a83e702d4920412783e6353c03381eb1a963514ab982b109ce35840d981df0ba64eb438683711ab6049c6ae80dd047635421b8c0a703e607d415881b30b460dc4a3c93250a3a516a1b8c64906e11c366a58d4509ce35840ef8027004202ec23a847b1aba356c093c35f00724b948c587bf024e1c329d6c1eb1a96554c0f98d4f03d6352c0178027004243446ac84e71ac2357c241919d0dfa06cc9d693392a66037aab9c1f31a9e07ac6a5802f004e008414d8d652ae246746b084e71ab217e48685571853635941478d512aa64eb2ab7c93d1a9d55a623d8d60aacf174c115555fa48200ac099555ba452352aaacc0d9049554f622e835d08214fae15984810d054cd62e993351aba0aac6a782a51aa20acc6b2828d27d6203433680b9016a1bac3768d612a7a158a99ac2ab1a9e019c1528d510566359414680b9016a034423187430e761ea491e86690cda18d437586ed1ab635842b285010a3a351c99a82f50295554e2f6823f1ac5321609880f51909553e7398d5ea75b03746ae954f0462353405293ad1ab2554c11353ad81b2352409d818f00ce03746ae80bd07b2000c2738eed1ac21c8c39388192a6a0a6c6aa93ad1ac9554e01780a70799553e22e845f1ab624c46ac536586924d92aa3c13b23454e3e0d9938eaa7b15dc6af553b83220a4c40c553580ce0a6439e530785220a5c6a893071a9d54ce23b86fd0aee158aa7fc19d033253faa94c3491aa554861a78d52aa370d6c6ab47c98a6613da2a1c0d10935002e11a8d4d03d603443e487d910761f0423683d90936002c2e9822880170f64236884b25ca0ee40058d5b0a8634946b0478185361e02a8ac47b06e1540e6a7928f1a8d53fea048d449b0314748dd4d2588be360441d87c90f821f641db8b0d06b610ac6928d569b03062c14a80d108be19a4336862f0dd636041db87c10fba2c3424d842b0ace164c551802d1a8e06548d1c1311a8936061ac85930a4e468a692c9fb0a3a351c0ca866b9b023512005c35f1ab60d6c6ab800b06b209046b1829501a2117c3a187e70e161ea495e842b1a4a19a433585d30bba3534a7f8d6113f606d46a581e3045a353aa7fc6ed1aaa0ac49f494178476352a692c35f06b63494329953aa8134afc6a34d81831604d23d0c7a105f135b62f494089ad30fac6f44c0187aa0f6488e4b9f8dc22e7a591c6590cae2c8a5d7cd81282d2dc65b88311175d2dce18b8b70945728ac51d4b6f96e63002135c31d16dd099e6b4826b04ce35b26b4cd6904d23b7aa7ed4d114c5286e29a811693fb27f4082810b153d27f650d810d13f92e7e37186e5173d3a5e9b88e969d4f53f475384351ab953f621c842d1ab54d3e240934f0bf200bc1e654d780a20ea29fdc0bf27f550de023811aa6ef50dc392536f809e046a45dc42d1175434624083cc9fe34a4424b4fe1845a4fcc144400f801e0ed27c7ce71202608c48274e71847208fc7f14dcf861a06ac1834db5941e042c56a4da99b6a08e41208da89b6b36d46e74e2f98f6083a713c23f1c2308e47c74d8ba6de535c11a8e6a97bb03e40ac4bd59fc23fc25c8cb9106222f525cdcb9b06222f724edc3dd226126e6225851113f508561d3802f0429246600c802f074d0f9e1f385c8922704348fa48ed9b1638ba45bc8a91c4d007645b801d00d601b407f818911d90076868801c916f244c45b8531130122de45b8e11129e26e2489d4ff0152027c9bb94ff039e276c48988ed916e04144764913a85e007436282ed002a0094a7f81cf02263844489834d048239da489c0711d06) (q (ReplayFast.packedGroup 6 0xaa498d4157812e009c00a802900e200746ad8d6308ca35642f583ef078d026e6a882351a9a026c0a8d477282d026e1599594812f07cc012801f005a21546ac89291a8e03e407d809708b611b4235846508be35946b08d5b1aba147421484210c7e1a9437b8aa3093e0acc6a684131a8a0ad4aa9409783a6358404b80cb01924c346ae8d5101724f1a04bc4131a8a357c04d8d4d03a635844948d47003e009404b818f033635246aa857902a208d46a893bd069a2b4a0a8c579014a02e499c9199065605440ec40978136353499a8d552b42025c0ab90151ac9025e04d8d4d1aa64cd46aa89291a8e025c0f9873b24b2086c11a8d5106924a3c1998d4f05e64a7413282c8a66b104c6a2809b2ae5405642a8d59013635342ee865f03a635844948d47005a007c01281f300ce01a44f08d4f1ab611ec28e842901764c9432294f48137026c80a82a51aa203242098d45056235540cd9334a6e3120c37e9338a6cb11eca03530d803e00940f980bd019602ec23a8d5c83a700ac0e98d4d248635540e98d4d2b1a354406484131a8a06740158229266a49020e9c4131a8a0b7c6aa82351aa2074c9c1853903e6354c1a4833b2a8a0bba0e9c2351aa2104c6a289291a8e07cc1548157261a0b7c6a48d55069a0364199814f03a5055e4948d47005a00ac03380691a9e055c6ad530d846a35441549371082635140ce88551ab2139c04b80e102761c524d6c6431c89055e23e864304c6055c2144929aabe4c346b289ad1a9a104c6a2806510aa356404b801f004a07cc15493712b3602ec06c80dd1a92357409d845f1aa624a46b082df26ca3552acdd30d1aca104c6a2819500ca21546ac809708b611f424184770e86356c6b08d5d0f8a0d7c27383d90769557e6a889ad2b294c364d68d4d0826351498682df2b4235529c1c4131a8a0a9caa9530d90aa35644d68d4d0bba104c6a280e1003e00940f9955f017a032c06480bb1aba354416f847508e235546a98d611ab60d249c1930caabf26b46a6959f082635144d68d4d1aa60b7c6aa88551ab211b40ca809700ca1d0c3e287e7101a1cec91e85dd01c200b40f9834906760ccc37582f30cde052c3178501059a3f240538d5d085253169728d5a935b26b480ac02b04513aae23a85770ab926b601592430ba6355480a8d630bda179c42a8d591aca11b42098d45032a019404b80e1005a00ac0f9958d1aa20324920893d0e761f9c05c8d4f247a203417a814b0a0219242148d5b0c6a26b43378eab1ac1405620988550282181c80a82b30135405681494c50bf61a7c07e48558826351400f80252b36353416f8d5510aa06740c78d611a9211fc9e8959e90ab104c6a2959b1a9a354c16f8d55202a557c2e98097005a005c00f802503e6568411a8d5110aa0d246ae833b0666032c37586c12b8208e41188d631a9617942f586a51aca03ec6a380650fce2034337862f21755686153959f846a3542acdd55f005617cc11295911ac5405622d955f08263514012802b03e6566c05290151ac6090411c8d5125f6353280ac5f30bd635346b282df046a118c6aa8d51202a3572acdc1f32482353411c82351ac635442f5939d1ac94f1e2098d45003e00940f993c6aabf00b4aaf83cca78f4f1c06e8d5525f655caaafc02d005602e41138d4d2abe0f22acac2351a9956461208d50ab1b0a9404d55878172089aac1c2411ac5405680a8d52a6e3007c01281f3017a032c05d84771ab91d7e1848262882707cc09a4097851a00ac9208096813700ac9204097805a005c00f80251a9a0a7414882971aaa35446a795832b820c0c04b90bb0462352a04bcd4d053a355404b829f1aca026c9c78d608137353414b8d4f053e35943218d5b0c5e0a746aa95830606351c1798097003e4c1c6ae809b01c214144d6875f0fa21054209835f26e2553eaa78d58ab0735341488d5103e600941468097053a355400f80bb052e353c01591d1058a0cca04bcd4d053a355414681f32b0e0cf414f8d6508fa356c2408d5906be120c6b0801f052e353c1488d51053a355404d809701c200b400b802505e657041818d470a0a26b43ad875f0fa2105431790bb1a960784ac15587853e359423e8d5b090235641af84831ac20a5c6a782911aa20a746aa8097051a0384015867704be098c13d82f30606352c6a381e1135a1d6cac1c0390e1d4c1e14f8d6503e611dc98346418df21904352557f8dfe1a64323555faaf2557a8c2c193230955e61f88d5ea8130fbc9d1539d88c611b42348d5d1ab2356c0388854a5a3032c39a8d5706d2017c1e783d907c635646b185f3079149be23182a10e7949966a780670e462064928cd55033635140cb940890bb0aa493743b98772067c0c98d551a9254a442e43b988da0a6c033925107721774a388d4c8773019c14d846d01961d0c3e283d903e60ee2928c0cb0e861f141ec81f30ba60ee61dc81351a893f861e89250849b0a6c126480b854a3f8416541f3a5a235740f98d4d101611846b081b1036655e2405c1f31a9a202c0328d47035206acabc480b83e63534aaf939d1ab2202c6b285eb1aa6357c1f8926490174b446ae80cb273a35640f98d4d031602dc405829f0e7a1c9c39a8d5727430d8c9d05579aaa63512aafc2391ac54e769688d5d03e635340c5845f2abe35140d781a9034635546a38d49053a) (ReplayFast.packedGroup 6 0x3566023808c9003041409f880105b118561b683c88c1f4f4c627460b8c9a0a2423e89ec83e707cc30586150c1e342a305c60b1a2535361028d4d05b9355e02080c102ce4d340a34d5584b20a226a9cd5320fe08c48164d53847208fc7f94d519aa208fc7088d530ad23faa6a9c2391fdd35466a88f97205615a48124d519aa208c47d4856920f5354611890729a9f0ca43eb45b7870216da6a6cecb0b75352e016801b02253526085810515b1351e085810515a13516038847b277534960828b0298533c5409c8e849657313c32b8ce2945732bc2a08cd894473374ae88cf2925306b431b486998e6192241ecf4302723af2405ced51f711efe34c90368f5312fc595474384b623648354735896e0e04265466d8d1a21448b1466b839205e409a90288ac706cc2b1463f84b2193220cc4190c99104e230819f10310fd608b8fac8773033493742ab94560c5c18e8a22852306ac7ae424f819e4972111c4590a4e46ea0f9cc2926f630d2093c04b19b5026e33f868708fa1932005c0d504fa4ea2001c1271a9a104c6a280030016026c9148d4b2ae255ba093cd5300060a746aa82912876354204dc2231aa1000e04d8d51046a353404d8d510006049ca0b409b8006026c6ac800b014e02940f980dd273a35746b2845d049e356c6a6836b047249fc6b1424f8136356423084631ac235942fc89288137117c236846b1aba359404d8d60824f07ac00580a5044e049c6a882411ac636642f691871ab1049e00580a503e603749ce8d5d1aca117c2fc8d588007093c1558d4d0826351400580bd014a4904115922b1a9608ec11f8d511ac6037406c85f31aba35246ac812700050aae12784131a8a002c05e80a7046a08e46a88d631aa6037406c83491aba352409d818f0772206439e87230f821cd41558d57000e087c42593a11ab10ee603380652a050aae00580bd014e1cd402f8d5707b2553a127c4131a8a3554ab982231aa235549148d4b0072002ca3884131a8a03646a4813b01ba35740cd80bd047e089449e8d6303ea353c2f895350e4e4b42111c23b046a088c6a581eb1a99088e00580a5046a49046a641d98af24d920a8c5772319002e0ec800b2b29025e289815a801707640648151051a0acc15582b11aca353c6aa80670446357423180971ab20f64120823b1ac6352c0f5800b049e174c33686690dda18d46b08d5b25fe34947f08d56812f025c1118d5d02a20aac6a782b31aca02e41dc883d0be6355c1d593c71ab50ee6ac181d8812f07641208d632af235641dc8d5703b2054411d8d4b044635741ad946d012e07cc2e9884b02621f046a38d4484470764ac18223261235621dcc23b1a9607ac97f42238446093e0ec946d282d088e0a882b31aca0aac6a780670562355414680b903b2088c1fa8d5b0772355c1ad824e87eb35946a7806706be093e2e9846d0192025c0f9823b1a964bfc6ab83d5076e1f04098873d03363512126c42b082105460a881d99aa24e0c6b181d9049a35342f99470849b09346ae8d5103b2015c0f9866b049e118c22e8d651ab60aa403880ba849f19ac6a98d5103b2015c0f9824f1aca0aa498a80bb11120d24ae3424f9aa219ac0ec8057012e07cc1278d5b00e2468c05d424f9aa2202c1fa8d4f052e09346ae80cb0f7e019c3f392bd0e861ea40f3863f0c6a0a9c337824f063a35523dfcd531aa24f34928466b87ea353c0f38297049a35740658d5103b202e422d847f08f212046b08d5b1aca53fc31fc0670fce4af480a43f584624a3a126cd512706358c0ec847307de0cca0ecd3831ac6076431f824c87730fd4a20424d83b2356440581f31aba0ee46ad824d1a9e01bc98192fb1a9a3f7c0298d450cd6462c14e8d688cd7063c0cd930c849b35644058d5d0772356c12687bf1a9a0a5c434866b23151efe0ec81f300aa0a94784424d8772356c6ac8d5d049a4a2c6a6424d90164b943df925903ce0a5c8c593151aca494412682a725850ee66ae81d9012e07cc03892fb1a9a0ee416691a3854e355416f91a29fbf07cc7ef9302877307640f9807125f635346ac83b91aca0aa405d80531a8a21a66a983492aa50ee622f83d90196202c04b81f3053e08c46a58d53069e0d246a48d5503220dc46a792652a6a1f041db80072a8e017a0eccd5901720b3497a845b10164e0c9ee8d4d2a42352406388691aba0ee46b2848308fa07646b08d5b0f8201a49ec8d69aa5235521dcc29f0462352c6a9827b0692353c92883b9231635a2434d5211a92031c22d80b9016602b404b81f3263611c49838d611ab6064c034873d0f8221a48d141d983b211f4a628d5ca7bb4bd449e922905114c369868d54a78f18d4243846900760f7c7538e030b5618a2405c80b043e3532405c5d310154e0e11c823f2ab6353299ad21b044d4c361a68d48a51f35446a5837185460dc2937c2950e7940561658265049935a6ab48d5a9abf14bc2ae4d4781960ac415582b31aaa353c6b2819b00ce49ba494cd5f276e0fc46b194712b2118962cc85ce878f17ac96d8de90c4a0dbe1b785ce83b307641e38d511ac6565405285ed0455217606d847728b521561b18d688c7f546c19943c781ba07666b181d91abd0ccea1184ac83b311dc1fc944283a7064c9ee415781ba217204dc09b00ae35642328d5b0142116c2b98447095d026e0ab81f30136)))) (q (q (ReplayFast.packedGroup 6 0x2c605891930c4224ac057833b00aa27d44ef83172471464e4a2919320fa09b2887c59f0ce253d2790d10f1e41096e12d830cab5b1a941828e04a0f70ca4ae3907aa66732747ef51c3a3864ccc89a55ab8c8e19341578e04ab430ab49ec559f8ce230eaacdc97324d2527aacac8c503fa2472ac8c3910b9152ce31184f10dad4c4e98982e49c7b16740f585ca9b3f46746a286469af710c44244af79af638f2575caeb02d2059c7214aeb800605946cf4adf95d62b7c2a38af69b2301b4a594d7b9b2205ac0b28d7aab1b148c29584c6ab07560c6ec80d11b8d560e06180c521493cf679e8c2b8c2e186c6154f3d9e7a30d219ec6ff0679276e1e989daa49f449489d83d12295126692784989f87063c0cd8fc29b0f018c0348d86aaf31a94abac51908f632b2ab9c3070f3533ee2b48cfaaae318d49d0556f857e2d8aab4c45d08621254927d29100f9443e88784e722094616236924e9e5f057407e4efd819e46126b9cd731dfa35d421c8f2eaabf1c042b2555b95fe194c565509780ce01a484b555386ca0e440ee8422a8cb118c24d53e58b324f9493f536fa8ca4dbc2e7555188ae38aaaa7c63f08fa3e82aa3c0490425207e54d8d2517622ff440f8d22aa6747e464b4bb38dbe1b945d94f4999f2330c2a08d149e83195c7a44ecd89be045a762cec5031a06547664ec59e823b12a43c259050d18ce3198d00922f11f448b4d3ba73a34ec006536780de521a9abc06526ad33ee22e80cf03a64d9a5eec6290c4e0fc48c84ac383560c045ee433381ba11dc1994ab9814602dc2584aad955a2b0c55c45bb8b1208142dd4cb5996a33ea60ac53d0a763052a97c329060d54a687f8887209d54966a4810d1425532623194c8a99f533c00155218e0245b4381551f866a431aa88d5110311546e16490a4aa2314a40b0550380ce0a3c39e54ff81ba12c2a7ed52505b14a3e9478d229b77019c0318dbaa60b24fc98286faa9df09640ee54e78d3a1a842fe43e58cb2195c58f412ba39204ac1f254df9e8618122ddc60d0b755346a3483910c55461e8c38344a35706ec8d554c5835a05728f4d1e9203d52de35793f496f30c5c5bc54b18b0e539aa42c61f1f5d47f665086531881165640987ad037e47f42ca856ca7bf03149ef545b8b1e1fdaa28c3910c49510e5608105147151069da81dd287711f42105423856a0ce2a0bc227045a0a941424adba9a253f40828adaa80f00b400d811aa7d72e0432b8baaa7cb19d43d34bc39f6a2f0a1f3c3ef07cd22c60a188b105b125ae4b582f89ebb050c7ae536980a2171c9b44aad955a2b0e188831d1585351e6a3810d14b14f7e218845d249905b60a18105290205b2692cd251535391e72381391db1207e0dc881ea7bb0a141168bd497d72e340868ab495e7173c1f585ca957f2a343288a9685330a7414c902e95072afc5f58af303722a0a9edca85147206f4509478188de1e0264ccaf9192e54e46894afb993254e457d53d98d3a1a8ca10412f81ea04ba8a1d143229237f421893faa7a70c74a77516f81f2057a784c18d1e111ac6358916e8ff706343fd53cd836654ca9e3c6b32aa1092632a8248a777185c9c951cf80ce473a884c1a722112c362318b0c8a7f1b7c29f4c17816a305a9d4c23527b524fe232893ea74310b4a9e539d88be55d22fcc5f927d54d8623f9338a5fb01ac97e50018b3e40024cbc0bf132d227e238889e8b6b05942da4d5b82ea356a4b6c06312d905860d48160894b035c9ef432f865e1292848c6e3212132361e89450990701349b04c338ca2320a411c6511045308632b8c8c982f0cac6194c0f981e30842a08c16a707191c326848129094dee10792b704254d960698e2a925314744945201809a4802784c0c1296d04b60ca812c8013139c004821f1e11002610e80089c2b09a470a533d83564cf204bc1ad01da05f404b52c3855e190c7c14741833e1d02600cc012586444a9a6cef921b9185634c86a10c290ac6158822a957f4d340dd81bf157d4d36a888a369acb218caab88031aca14223c6c5410f194c863cc82e0a62b1a8c34d95af0a364702986c1cd06ad021e18280872b8149e61f88de8a2c749e48b153098d7e537c8588faf056651da983c405270e100a97dc62104dd3f667ec86d51f6d4a660d39298a537165c8344107820e4a6a97ac5890fed4b964068668a5a3184c10f9062a5870f7c898528f9a32198468e4fbf9f7e04ec78e516f8b1e19842f0427980ee45bc13c528b8ce21e9a2d1c59f0b46098a93fc64d0c8e49be1578686a4d7019c93552658b064b8a76ec04f2961099e76e82671ad5497606c81daa4a352541b6524b824a0b92400c125100147ee481922ca3473e6c09d8eeea31740bc17a90409fbf3f7c3815187a3f60b8283fd21b18e541ee1948fdf2b5d40de1028e0aa057117c24b501587f212a27f9c18f03851fee09e87fa957704140858aba9fdf17b446a4feb8d82155433d86fe9fc30e442e84fdf86a60d448b687009ebb482c791c8730f3e0be277ecd731e453b7603982671dba09c477e4f4386da46c21cec02b005e579c1ce83a69b6b36d4086810514b93c26235924a9d7b1b043814e11a30235a41fe4bbb86220c745dd4d6988e210826b2c42d08664be26b1c0b727c9358612c9431179e547a344d3210d120c1a6aec0472a5d356e07681a102b5) (q (ReplayFast.packedGroup 6 0x1549b65453a8a60a0aaeec10d2825576e0698286abb30bb483d4247835a091a615cc2b2baf181c2cb8bfb0b95572e1009548ab93252c1d155c5822e000aae1c7890f2a472a6d0c6af0dc254e457c85351b423cdaad8c0b52b612c1e37286e1160d570686893b90dfd56f61c685c8ab7707749da8677084154861169520a42718446638c9b24262bf2adccfa903a20d52858c59721620d8cacc4d178c22345c3298c5eab6b0e6c2e447218e424f1aad9ca97148a194c7f08a50aacb1b7c3708d1e81e303c461f5547872a1742a90c227054a0a0aa7ac35301b20b2aa6fc0a5017212ba617c61b0c2230ba9b2c18526c947ae9f191eb095d21a61168868a9b7029c9835333a57e4ccaa56c22718e623daa52c93108b1508e0d59422a8a754dc1434c7b8d4231ec2e54211805e006c1084cd7996a335aa15c0a3014e15824ddc0a31375506e1b1959695632abc2a38ab08bfb04ec78a45a18bfe17f423f85a0a7a30a0caa38286a77b1aa429e91cca70706cc05d48b1897e22c213cc65b04f14d9e2998c968cfb19f433d80baa6bf0a4c209533381d623b28ffc4b7021a24742664f238d8a3262611c2ed21ed304618e90ab02863c8a584c4b916120b624b5c4bf12d52eee607853d0a8e30425bcc53d23fd2d9e08693f48ce719cc33a80ba95932b245dd8b6695930c445bc49df93be1e9a0b7c16f0a1d259e9998ac9148a259c6118c13100306ec400482d9faa1c0231cc81b105a18e299ec6c120f503a605280e892cf14ac4b353338a66259a98dc14d1f514c360e681c92332464c0a9830aa60b14149825303869a45ca6ebd3031ba7375c218842d1ba5375e86984391bad4c0e6ec90e7086a435296ccf0504763b82936c94b05aa16a2002c0051939491e2ab86830e09480638195c50e0147761768356a3ab3bfc35251d39bbe46a601a80bf00b54676a4a8f429b3f1a7c35194de940304345004c25865256bc6128700848f091c0ad82d323a9004e0098d9ea327004c9b34d91802636428c4c013266541ee009907aa2ef004c9005173802654828b6c01327052f0e0098bc2a2d7004c8b9515b80264cf27efc0131fbd021e00980868e87004c3a14d45802635121cec0130739446e0099246824f004c09348ab802622aa0abc01302ad442600994529fa7004c7e94e3f802638fa833c01323513f4600995d686eb004c1ba4fa9802649b264ec01319393e9e00991d29f2f004c8ee478780261e1a7c0c01322d9336e0098cda9797004c5e5449f8026127a77fc0132b813b5600995c891b3004c46c48fb802623ea754c01326053a8e00993bc9d37004c9e84e9380263aa2696c0131a593a36009919c9ccb004c98d40bb802602ea72ec01322d500c60098030898b004c2624e139d263a6c2738e129c4f24747814c0581663e8258ec53b22c5277e8d286048e3706e4082871a92cf302c609910d1489250e02a9284926f13dc8d64935840a162481894da84073b2c10148e984c639141568700919f167c83348c9848a1922459c0131fbe0cb4999926d261922be34d8cad2aea4622446c62920f921c633b95449017035c25641dba24e446c2828f80815f0964ab2863e80ab02bc60580550a521a4c564810d28290486288905a823318ac2e540b3802621c2057c52500a9028633885da80af149427b40558dc63072029c67112ad008e37191768043139c69d401f81b252b2009c8e900260484aed8b4b1dfe008c010805528363fb411f862320f1004e090852b002602bc00f81190046048401080531982389c0e788cf12cd008e011942b11d2048402a8053003e004c4ef84ef0daa223449b8b1d0232042c09292d88047008c459880b0241008ea15812111d213bc4ef81da80430484010801311d2084c602942b00aa14bc2958fa7119e008c4a188af13be188c7138d8a804723a429580210026084c29788cf1f4e015c02a802313be188c7518e670bb23ae2011c0130a5e0284296808d0a563e9c46780030166008c2918421285607f402a88c9126e24d410f94a9086a39920edc1db11190e0e1ad83829c4f02bc0299157069e33024f7d0df2096177487c48918ca622424c2d027046241da4c1cf91202215a4806484d8ea221324bec21d06320b82474c8e90241259e02a8967046208ec72e48e992fa14bc474497d8a5627bca9c897c92cf015472482351c9924e672e82311c99202e057801300a6455c00f89671015076ea52942b127202bc050805700a6007c00981190242464c8ab810b039e4d040ed4967839e044a4a2d35f1cf124ae7138f9704623ea2057c2e7015d21f628084208f5b139c77b471d86223a348ad40938126017a136c71d239102be05788b28163064c0e140af803e004c05784c9023202c443e41db9c1e3a042738e888163014c009801f099204648ab857f1f5902be02a8053015e02c44b39549024a08c477740b1815e076c4a2805304da202c8ab8ed501fe1abc050892b128a015c16c93f50f16181c3d6840308020d148848395061e3af47e540af928a02c44c180af04db13b409040af815e0284029880b1de6455a0edc0b113de25144958053130a076c40584ed04d918063008f1683b702bc050852b03b52616029801f002604644c28fad036e3f4291cc4df187d464e0298fad2bb502c6058894493eb1afc36d40b1816246444efc4f30241) (ReplayFast.packedGroup 6 0x57be33b8704abdb0f341fe52a18dc61b945ce4ce5a5423392af5c25d2a19105e20b864cabd30e046534ce99f7a04ec78d43e587ca2d5c32d8c5a999728ac674853b199533fe5158cfea9ff53fc51055dfaba61b2aa7fc6591519444623d86fe874f0e9c7854f0da2223c3261ec37d06fe30f28e1c417276912c60358071013e02b4258514ba5ee53fa892cf15218e0b7c82451038742526a1d3d1c3074d3d7e64a867f1aa50a9615289b49e730c7450a4ea79f4a08c47af4e47a2160f7c8814e1d9c8e04f409d8e1c9d2f087c5074e959d4e3a5c74a4f279e4e3ce2785d12507be0f848a54efb89021bfa76cce1d1df604f411a8ed9069e3c2aaebc241047242f4112907697932bdc1188bc8a293156ca9d8a1d229154eea9d8a84aba346949d5905aab7b24f47f781dca44f489c9f98350ab67366c4b355a180a20e9264acc95186154ee2478a50a1cb54ec2eb85d921c954ee82285d520a1549682283d92091543604d8648a9b346942f5905aa97b0abc12e54b18c92192c03880b2a9373be44b3540d843e2f227eecfdd02763cfa892d12507c64472921c22524860d5281dd40d207608ec7f64ef7a0420f6480e49459dee08d44a24ef79cce04e477b53f98b8e3002856d0ad21714d3680483d92019415e82b83df20dd08562e38214a467030491952d5a0be0f648375261a1963c6416f904ca3870d8c616515f8bde3d0a2fbc5f7046a3fa682b83d520bd3ee605280b503a91c4613d8710984f11cca7f4c15a3623002607d2d503a92eee5dd8c0f182a309a7a2c037006a000a0e3c0c7038d3be67a291c29b374d3477c8d9a94ab12a46004a2394aa288a7d9d3b7275655127d8d26912e61c0a53cca7921ad391630e826e992b536461b4c89891e31a2511ccb91a0e151c5114a55aba229545114b3181724982545c0db095d2a0e154868294f30f5486f4a5f86fe3224a5e4a3795f2050c67144b398a612cc8af4a1f85661c0234ac695099d2846037806b05111fde9fc80ba8f03163c33087f68cdb1a74722943d0e0116be362862a85df12fc81840d181a216c435786c710a21e2c33682ef2b1e287a177c0d10cda16bc50885b10d5e1b1c428878b05de47e452f42ef8a5616c435786c710a21e2c36282ef01a219b451b85af05ae07f442d87b31506075ca9245af8a66297c2d886af0d8e21443c582d7123e2a2c0fe852914f21b8c25c8b31296216ba336c66d01a229fa10dc21b0f0119b62d886af0d8e21443c580d12a0214cc65040d181a2526c2d886af0d8e21443c58a132916294429891f914c103462d8866d2936034435786c710a21e2c295944305b1034636282ef0d5e1b1c428878b192a075ca768fb909fa075c7dc8fbd0d5e1b1c428878b192a16ac42d87b3079e543c1fb83f907e2194c7d88fb71f660d1c01d835b01a2117c7f454ed83722af2a4dd49b0dc214d4528865326d9526e29985b10d5e1b1c428878b0dc2540429a91fd1e6d19b6a76866d0b622afe54686af0d8e21443c58abb9d862be2516c2892a1a0a2a336c533157e19b4a4d945893ff27fc55d8a2caa4b0d1c15b822f050624f47cd550f8dc24a12a76c5b10d5e1b8432886c8a88754946a48a60992b510c16c4a8b992a540454554658ca629425f4c4b721052b062c790308443163c3318220957b2b040df8af494ff2a5c8848afe94672af453f8a3317d1001619480049c2b0344a3244d9817e38521cec0270739071606781c481e3136407854e78c461efaa64c59b2b79361e0328d86a87b0bfcad053fd8306137408b400988d60022305c60b0c9119ae0c1866a878f12041e3538f89064e3a984c29529910dd6ae38374865f02d41974c8d818a3232909c61d26111d0e0378742a2131abc8df439d80320e727e8c0cd2a75093e0c9824e9f77571c88441c5832607127c4c6e51c152bc6ae38fd0957b2af450681bf15e1367e34d8d9e9e0316c45cf92848753013c1d44ecf86fe0df45244ebd8b621b22258c4b108b12ace27c90f6820f1b9434586930dc22acc5c58107144d368625e8c789a570ca44164bad975a18245d54c398c2e2eaa336cd0f1b42325a2d8c5b10a6619b255fc8fd157e30e454b4c2b93ce3c044ec466d985619b447e8d2a859f0a041674c2b8d5e1b2c428884f0f161e546158a6118f20b5c092823305c930ae61583cf0c0e552447e81fd152e56cca1e4e21826a49a40d183529b2714c47aa4d2b8c2e2a32336c617192d16c62d8852b0cda484a489cc4f0ca633aa336c91315b2284c3368ae6922730ac6c994ed1226328453091fd0dc235248fa49139856364c36282ed022e54948fc8d2b0f221fb4911891329da35f26c9c617192e2be408691f90f221fb49118cc29a2f0ca475e45b19f1214c42d88c2b1f120e546c98d170c0e3b3c7104f89a426364eaeb85b19b2616c49b68f890dc21e4c57f8ec3152d3d1e57e860915f13b3e292898c9c431ba43c993fd05ad365e3088afc9b2733e46618af910022a3219ec47508ee0cf25c8cb5f09952dae5c68b91062a2daa6becc450ca633322d8c5b12a9100867dd8fb71b2e3ec47d980211d9d335e351869d136a539a65bd50f19ad2dce211852096e32dcc5b84bc99c4235f46c98f46945728ac29e8cb691bb12e446e4b8597920c445c2474188de1d021e0c3c10ab953f6086838129f930ae6158c2e80ab))) (q (ReplayFast.packedGroup 6 0x16747e9808521690c6eb0f9629073e0c6cac486af2c3e2c1c364439f80aa2cf418dc0550c4a0ddcb0f85290d5e1b1cb1488510f562cbca268b4684db1abc5b34055ac3e1abc02a944327e9015602a83950c4a587c3578a7f0dc22dac9424255861e502a02ac0552c3e1b3442887eb04da1b147c9839f283e24f4295894304aa4db4a0086e1170258b4631425598062b2cb0f86cd10a21e2c16b82d90d5e213c3ca8859102e45943cf86c51f260e7ca0f806f048a0e3c25485ab139e12342498b1305860c6c317865d18d6438c5c08eff04aa311437987a9061e3eec627465d80de3e4c1cf838f09b6135c789862b0b821b048ea942086372584122826518c6197412c8b8112fa0bdc18d8818939f15bc0b5823b046236c4a0c9038928701542958c5480b31b8c9424055ac3e1b143f58f9306ee09b4132833f163e273c02a86cd10b2205c42887d30966123cab684430326016402e89431c81273e362852b0fd63e4c1cf941f2c3e1b34428879f2916273a58fd61f0d9a21443cf878b0fd609b43628f93073e507c49e82450a5612a4132833f0ca60b6416b89cf163e50645a88c3128d209643158b7721c638f461b4b5180861b3442c88170966123cab6819300ba08c4a248db0963f24f4589c4db2075273e1228d0128d209643158ba721c638f468349438d5e1b1c42c881710a21e2c16c894302d6314a3f5c52b0952587c366885110b21e2c40b89cf0fd62d445898b1f091e1b1494282ed1a792d462958b50939f14ac362958928d218ac4e7958f16262c7cab68e3d167615045b24ba3a01e08ec8534b6b8ca62b2c8df8a50955b510c0014369ac2e416a136c3690a4e1b14068862528d258ac1b48aad2b7a0ba41cd83770b3221d419a826d1e6112660628498955b56f41c893ad0c5521d612c860a8bd3155c05d43698d8a0344b1589bd2c461894b16833506ee587c35783690d8e21443d58d1116d6472443a43698a4a588c06886252c5658b46e686c5137a0cd4132837728d21664b0f86af155a579c8e382d502be57fc1b485f10bd20ba482d826d06ca45f445c90c519b6432c6e89041218e3db486786c90066066421d829f28bd2ab60688625071e510406886252c561b14b11962d066a2ab4295855b05d2432487a887504d614ec2a08be706222e8a556c0d10d8a26f436280d12c56095c2cc942d0c4a0e3ca1782eb09be00c426296232c5a0cd4a3495bd0c563cbc8b78c4b1e62506400f8aac9e5f137c1c78d6d20b6108488980b71e5d58b6a14804b1aa926f6a34862507ee26f2b04c5992c11588e068962328d256f49d6562b81a251a4ade86c505d20b2462556298402538ab13d2ef155158961fb84f49817326c63c83b31815588e06894690d8a588c4dec2e92b7a26f2b11c0d10c4a51a436283f70c5558862f5918120b53566a0f8d59014a098a1b4c6c306d1344627d8d10ac3f181ca3485b09cc339841188e509e633cc4802561d9df2586e1ff8966abff1664aff475f9632486a383ccb305461d7a130c70704c1583eb0785caac3319c40ee5617a85e4e2a60acc1512cd585623b84750e09584e03b8b6293bf167c4ef556faade2ff2b08c60720023f2a9d6c5990d8219c49d689deac1f52ec3154fcd9262583a31cc6391f99583e868864aac1b0e347c945a9a34e16a2008c35f002224fa9c5c6790cee02ea34bc6bb0d2d0b3e02482ce8bf71b0433880530e0253449c543c18d82255c38085fb03660f02b05cc410cb62cbab04c6c10ce2581494591810c094fb69f688e8a41b0cac906560798be195c68556058ce224f49d35603880e4ed2a7dc6c10ce2580c94554d98d8219c494580530e0211ec196855c9c7b19c4a6c95bd29f52b3e71e8acf097e2b429d6c1dd20b6187c49e93aca9b3536431654d188f64a2a619c4b7186538f625c84b715b93326a6886248d2f1a5c25e4b878d721aec6644b7f845256f471e481da8d218941ca862a8d23108482d45b78d8e1b2442886e30d221b94950881d170e16dc5bf56038a221bfab00c60720d616c2923c0b5016e0cb492355efabde2d8a8f7cc17270935ce6b990008bc747bc2f155ff86d2173a5dbcbb7260d31661bd8a4c8ac7158c62c55e9abd231a2afec47d0dfd57ee32686470cf24e12afcd5bb06ca4ed250fc2271956287aaafc8b90dfd1c1e12e91d1016a02e433c955f0e0d57de676879b035a1c12afac6490c96169421055f382ba06ac0d68702abdf196c63455138836535633b86469abb35646ae80a72bd95116a268c40a64333e432b8c54948b54ec522530f8276381a927d4cf1c950da61b494449faf1bdc45c864698bb10844fd95ee96472c8c62e45e18b1217826d3c48324fd35ce8b893309737195c374426b97360c5c1354c5d98ba196c5ad433b860e373c19d4b6f9d2a04e46b9426d96d621d41368b6e84cf04e41334039806a00e46d34fc79f8e0f7c7eb511d8a4a2872889c525026a02dc4f44b69863a0c5c5b44cff8172544a5f7cca929aa32825d4d5f31a252e6e5d4831117dd2db605280a70d0d21d65b68b9a8de31ad4378932110e92db618e831716d9332e36f930e93b7332c67f43d7a49e276c88e83d722250ef61b583bd24fd57ce32b8c68a83f507c14153c9a792329a556cbaf155957c62b28584a217294432b8a8ca20b442c1ec91048b7f16fc916838118bd) (q (ReplayFast.packedGroup 6 0x12043824b2d81da30fa4c1c983290d2cae4e7803e964700bca634b1f977e2f2a583c20f007d2afe998893d20012aee2c490308677096419d43c18ce2167c1e04aa7954e09b45964a3384b23e14aa792c5179519d612c85db0cea0cea4e7c1fd29c5239ea7d94d88aa7101c47342eb960e015401f86170aa62aec362949305d6075c5198d308aa72aec30b803f00aa2c7c55f89bd0aa6273c3718ce2939f20d48ec89ce8aa70344362855300a63d3255fc0550c2e2afa58fcabb292d2c1e30b805519852aee02a8abb2212442a55dc61700aa2be24a1c01b14fd182e3058a2c8c2f185c4a14a378cae53f220ec559083a55fa4fdce2b07f9273e55d8a8c9133042c71348878c1a4bd2336c1f90cd9088635c8220908f1694a8944178b4a105a41cd4e7296500260ce80088fd7120c98644898dc612223c6c09f2b711d0615087408cdf02e49f245b78d661e3214fc1631a8d021e0368086843706346ab403f84361fac423803f13f60b1414f86710cf620e214fc21b00aa1fac423832913f600fc1a482c5065a22149c5829e886f0bb4459403f80aa086c44c84370fd6211c19489cf13f614cc01f832d12ae19bc7aa86af0b6d20e6194832d193a01aca31466f915240f47d4403f8436015444c84370fd6211c19489cf13f64dfc1a4832b065a058c362862705622214809904f1f7a3ea401f829f9eaa226436286271a864a1201fc45b21fe0a7c13286eb0c5e28dc23d8e6508fe192c879888704fa033c3378ddf107200fca1c4a378c5e116c87f829f0dd643ecabf8193230211c444390f313c219bc0678e5493f7086c02a8899086e1fac14586c5030a4772423c0550436226421b88470a523d5494294591291211e3f586c50436015444c84370fa60b1458988470ce222149c581c92aed211e29987d3058a211c38087050d321b0429486470c4e46044fd847b095e0ffc88147eb80aa086c1f28a37139e1fac58383291e012c1e36287d327ee4bdc54186c1163d1fae51b821b0d8a19c458382ed0fd52c1e51b821b0d8a015433c8899160e10da58fc2ed1fbd2c1e3e982cb039a55da51bc9cf0436015444c8437160e1b1451b8329173e0f949424b07939e015410d8899086e1b1451b852f05da17ec3f5c0550d8a1faa51bc7d30e0a4b5c97b8d5e939f086c02a88990a5210da3f5c6270fd5226636285b11e9a5814b084437843610dc44c894300aa273c791852525424a1402a89cf1e46149451b932095973ea41414a37a7d62cac51b8c611985273e19486a91eaa543c68748999132250e35789430d8d211e6068885108d226602a86af0d8e2144295878b139d211e38285550aae3ea43e946a984b23d2ca3e443780aa10dc1f29458886f01543578c6516ad086e21b861700aa211c21b89bd043616c43548b1311311aa63628055108e10dc2d886a90436226667c8bab063a2c549e146a9803a515412c9429058a006c7a6859f0bb6553c53f86730c232f2c0aa830a843710dc02a852f137a185c423843700aa226435485b10a5618bc13286111756273c64b8af90f120c7408691650f2a498c90582f72bc2086c9e94899908e10dc2d880550d8a50a400d8f4d0b3e148c53f4437913210dca2c865718d5226621b80551a2910de565853327762c1c02a8cf918b61aa464b94af1e92330c8e6843711312c4ea2a8d55212a01ac04289831796553c35080b3029e4192583c52f159701549dd94af22161aa48df8af895930964a1480170036149453f86a12a3a419253fc63f2a9e10824e7d53315f1260e12c80af06164a2423e931a908f01544238983137b185c68a498392fa0f9436f854e92fb185c5ab484780aa211c4be8b2323c125f602a9393108d250e42889138f16247a423c8471225229676588a4922758a45ad484787ca52ba3f5c2b11f1d1f4e17683508f5352544d046c9a64a494a332d1fd250919761008ff88c1f0314ab4460b808e3562259c6e50dc22e2a246c6e50dc22e52221c59b0b9d0e7e7dc83548637173c1fb85ca84e70434aad425598324dba129ce5b047639ea02ac0550a66015412980d106361234b0f86af0d8e213c3ca852f10a21eac19f81630c1e09cc22183770b9e1a7c35086990b3a165c47490b5110a0a0c0bf8187073e0b0c07e82551059110e3058f0084e72634b0f86af0d8e2144132844306ee173c2c3859704e6211a221d61f0d5e1b1c42887ab088612ca307c98d2c3e1abc36388510c1e0ddc2e785870d421a642cb884704e60ca47bd4273ac3e1abc36388571056197425c8ca904e6310232eccf319d61e04673460fac3e1abc36388510ffa1eac2598b911942323c643840d2a0912cea228c4e8887587c35786c710a21eac364860b10b2205c42b882b0fa609cca1984d1289a043c66e8ceb0f02339ca428c1d0c1e55b42598665088509ceb0f86af0d8e215c4158ca1191e321c3c093bd19365214139460ba3fa513448942538d8a015418d848d0a5e1664312860b04a62f3ca3495bd0cba0ba44de84a90c565824b108c4b066a007c1668f3128562b2413595250462260a32ed61f091a015418d85990c4a182c5e7942f212a1abc36388510f561e7c129824506ee197417e90e305ee050418786c927ea03fc3d481c9271602ec323951318b91ea60c4827d06a91b26679944d195119765d0944d171912362948054873f) (ReplayFast.packedGroup 6 0x389c1f0904ea2733aac82547cf8f9e412a71cc16302ce3d64076944a974b4b0c81747cf81b63e6c10890511d5602f424380dd2066035c6d5877d0576397c3e783ed12cd0aee39487710e4a1cbc3918d3902d638e45d291390386070426c8fe304ca0aec81792c325f2074c8234eab8326064482693cd20811f3e82287290ee21df4108905101b63e6c06b8dab01ba40cc05e80a30f9e119463090470aee4f3449490411eb20d0496347cf8e46018c7e89041279a413400792311ddd1df606d849f9f36028c8b6421181ae36ac01a80db1f3602f4108877d209a1f3c45f849f00be27368d1813d2576397a24fc7cf208a11b43be904d01ba40cc14a80d71b56018c06d8f9b017a1c8c24f8819031a3d623e7d04b0efa41342bb821120860374819829501ae36ac05380a307da4edc8d88eab234a26ec2e983590a02411c3758469086a103c97487ce8efb036c7cd819301ae36ac23780dd20660a548258211208627343938241209e0fe405191d5117e312ca0491a5208e1df4132921ea3ab3e6c889d16d132d127e392872f0e46084482180dd20660a5406b8dab006a018c06d8f9b017a127c7e888192082063c77780f3222610d4823851d09d205840b184d9239b0c0c817511380fa01ec134816327aa40ba24fc0a3014a027c2368469208a411c4cd851d093e46da108d04b078a411423680dd20660a5406b8dab00c6036c7cd80bd07e6473439d872f0422312a76ed1132345084602880352752171c76e821104ca01f45d2842b1cbe137c86551cd81b63e6c0c6818f23873d648dfd2bf1ddd3b761d28edd08564676a1a8e5ea2df3e6c8b6d1a3027a444e9188e5ea213487c67084c6a2071b5481d4faf98a63ed431195e6958f1afc27d4a3d8a6a14c4a214a01940228f40828ac69ebf0bb460146338a6a3194a21853518ca045c2e586990ba23ebca348fb5222614b4881952108ae0b0c85a8d2b28d219fc7c78d531ebe0d3c88491610c2618cc54981bb15f9458672d82311cd5444e2e58faf0d321a7c43d82e71f1d2af655e93daa21338cc71ac2311c6900460348010a207115c14544179dfe4f62057cd2128a5021e7c28259251202bc7a584170d3a0c2c962847d1c7e460c04350ff84b24a240578f4b294211f45b6918328a5433e7c282590d4254320b9c1051d8606ec0b946958fda1a52287c2452c06143a866c0c72469432e2e383a0a17341bc11a90b8a167147445c4be788ea4e0a07ec69f0d4203f2133c26717ce493a831c019268940e6280855a96b308145ac50359802259a815c5130ab52d661008b58a0371b14b068054983716c43038bfb28d128ce29a805490eb47dc16c46758b3252e412c8fa10c7e470c5788eff282228cc33a483f897e151c24444198b322f3c12c862510ea1064b1646b58d6a0b8460d883e9fa7087c989958e8f0b1afc30e86d70b2e509490983630f0a56627afd4691ebd3f1635e8d4f2b5e3eeca12948324253eee1948f9d0e0256bc7d58a83014a0abc1aa8287030a45fa7d5cf9d105938660858e190b293e8e0fe803e9f3b2f3c3544f95964629fa4efd3a7127a277a3c2d477017239ca124c20104921e14ac74f7b96c24f2a79fc4e71e7d3db61ec8f2e98bb31745fa4f53840a2a32798c20b041200c2797cf4500bd3c4e820823921993c067e282391f393b4e7698241046a418a769d0b3047240d2765c6a5234e03e445545b7863a16da747c0d32a6d39ee03484650e7939be2e1946e9b9b1f8c6e64e658a4657c272ac13d1d1d2af655e81bb29da2fb2721c201165132de028804b145928e651c8cb7198938f67858f352651260e19489830d51373e83286a10c7d2f8e1ca86248677149c2cc94ef04b252e420b8af11dfe0ad48328dcf067645845f14e2da33a46c2713c5eb2755030e06195029c0f045c71d4dd188ba10b44364dcd87a240aa6d3c301263136263da945c93ab019c4ea400f8e961ef4273846b001e50fa6acc03b00be4f3c0638fa299cb2c648d34a39996e339250bca391ab2285a6c2c1a5034e527a6afcad316da53043434d59857e288251cc2bf14710db61b695c096d704cc60f8017005a2daa6abcf431801351e05c92e69a8746dc63b4d3da4ba02d49494d3193421082688c4e30d361b5a656ccad24fd131626284e29a0f0a9c8f64d01856223548f64cdd9c8604e47694cdb95d60f646c24a47948e2a541d98a7099134edc9d586fe98d711dc3434c6587361742631c53100a9219643283568e7f120c39f4c61a08a11ac8264c5d857e2d5a14bc61f12620ef4868905a83cf079c14b926a95d72bac7a98aeb1b1238b262accab18e647b2601cc0306a5314e2ce82090b9d30f66a58e22986f576ca294c3595160ff227fd4b509fe045c7584c318b325432613c0492aa9185630a92210b91307623c916c90d307ac4344c0d844e2c6499a4173a3b605ca601d30106a12f9e00194cf04e239ba5cace3315ee279470342f982860be25c8cb9105b607f4145828300e609140b98fab05ed2e463c4879124c61d9c17b8173048a01cc1434b8b990a475c0984b819342109a513c6e50dc2289a5bbc6b30a8e332a5b5c531074a138a13bc6df04ed2d9e23b83fc96cb34146448c348947029c25195ec8447309c1114b5b9f2a408480d90270ad230f21dfcda70c8d0ef61df83bc96a33514afe4b3d88fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126a06fcdab006a030c824845f057602f40db868901be103c398875b0ede1f343ee82b7132e1c8c24b904302921254784842b08620eae7ac8d29208d052603180c32092117c05e8567236e14041d584310876411c28e8f5902ce06340e0814910320c4c8bd43ab817a028ca1a807b127e0eaa24bc45f0872125a28cc0990252034c20781b52086035424dc893057608461fb8966836b411415d80bd007606d402f87230e561c9c3f180c32092034c7cd80d52066117c15d80bd1176126c823856712523d64032818d1fa20ee4a81904120a20844817440f939a3e6a0dac37701860aecb0d41298132029c0da8129043736ac06a88928253029c04c81b52906410c15d80c3209202f421c840f206603647cd8545263a41440948c910dee460a094d0430186412421c8073209e026415d80bd014617d428c904708b2117424a8567137646dc83e86710a02146c2d88f59188e266410d81291ddd15167cd87dd0fb61c9c397916d2339146628c95750a5a46da207c099014e4ea40dac3f122be4eda04cc0c32092029c82680990ad23e6c82580d9206606d482293a907e2389c1e58d9f235d06d605180a5014e030c824904d0ad23e6c7498dab01b240cc82581b5208e103c215843920860d949d48c4b0b8e0fdcad0440f836a411c05180a5014e030c82485691f363a4c6d5806301b240cc23082bb081e099413882691fc640bc9618f8320a218bc14a9309237215149c487e0881f028c05280a7018641242b48f9b1d2636ac23082bb017a3fc442441b5818641242b48f9b01b240cc05180a5014e3a4c6d5846105760d7c21881b51af61cc439687c10f6a1bec29d840e836b030c8248431057602f4052826504e209a47f1902f1f0618bc20887b5240d02660619049209a0aec04c8dab10123e6c06c9033006a06d482391070572183a0dac0d9206618e4061904908c20aec05e81b5092a1f6c625872f109209941348ba4836b036481980630186412423080bd014e028c2158439122e410c817836513d20a3c211862f036a496495e873b1352066477792af1eb106d61b281e31fc606d49d4480980c6030c82482bb10123bf248bc42b0872245c1b290429013064c31c865f0186412423082bb017a029c69c86890fba202424a842b086210ec21c904720860d944f489170a020a642a68b410a951a260db82bb01461a2231cd0510c7240cc06c89a19f360aec0619049014621ac3ee86898e4e444a31cc0630186412423082bb017a0a5470a87d910324d5c2a1c19d2385026604c9045209a0aec061904901aa034c8198f9b0a86411c034863920a20a5477e4639a08e0d7c0698f9b01aa40cc0619049209a0aec32f86390d12410a31cc03b1ba210b43ee87db19f6090411d87b90f960a3c1c2863927411a26823806901a63e6c06a90330186412415d8689205e1f3e1478efc8d13012c06a80a5189609fc7c194610b8e31fa2a1c0d52066030c82484610576150c0698f9b0186412423082bb017a1f743ec87c12272035481980c32092029c1498295051e4104828902f0c861f3c211802f06b226844d6884b0df2174c34447cf81aa40cc147902f052a27e48284099a09a1f3c76e904706d602646d580d520660a541479051205e245c4fcc0832586312a04cd04d0186412423082bb01321cc439b87270fc627e481980d91f36265c8b6813d1cbd026682687cf1dba411c04c82bb017a476c81980d91f36475c72f813d02d64ec44cb51db86d60a541479051205e245c21582b91091475e061904908c20aec05e932722db0aec05191db132d3b76061904908c20aec051916d0fba1f6c39387b90f961cbc8eb903301aa03646d58f9b086250d476e8996a3b748c48d151d7852a0a3c15b889320a20aec06190490c0e2154821803b085a0d749d08385047618e28b6c2bb0186412405e8495086236ac06a854320651f3e0619049209a11843e78dab01aa034c81989f91f36030c8248461057602f43ec9139849e4d5c8b691a2849f1f743ec8727049e000402f49f98576030c2a190488f9f030c824904d08c20aec05e80a700c627e4777819d10321f3a4fcc0c32092413423080bd014e029404f89f91f365564819913923ab4d5c8b6d2bf1eb144e615d80c3209202f43ec84951c2a4ea421c905110aa410a883c0352066018c061904908c20aec05e80a50862183c24a826504d21f64625902f26ae104c9c28f59060641024fcc063018641248268461049e0aec0619049017a029c3e7c7d9092a10e4821877d9ce6412a15dc2bb20950eae72f8e39208d0aee15d80a7075639cc82143ab81860f7c82442bb81865492108c643287a54546b689f8818702f406e80d7206636ac01a877d0186017c9d495d50422441c45f42118422414406e903301ae36ac3be80c3275200d405e805f079e389a061c77d0422414406d8f9b01ae36ac06e9033090e02f405380a50e461c9439387b50e5e1f3c1e7913920960aec72f916d209a030c1e2904307c2413c2f58de907561a0c1ac90470c5e10d4233841081870f3c01a8063208a22fc63083db09be013c7e880c3209e410481791d51fc64a04996842b02c6059c8e393d51eb1475686585c708565184132807ca2db412c01a857722da411445f83db009e413c80a842b250201f47f1826504d2171ca30902ea2db412c1e794832086) (ReplayFast.packedGroup 6 0x30c82482bb01be40bc04c827f1895037e03387ce8133027c6d580d520660204826807d1f36064c06190490ad2118404c86a10d3a1a8c05e80a503f20974ad682ff1eb2410403283411349027e040904d134201f6040904d0132029c05180a51d2603646d59033013e397c077875b00fa0994134840f205e3d640cc81f904ba05a4072938080fb03bc39880a3014a029c7498dab006a037c0619049017a00346bd807d2086411c21589e881df027c72f80a3014a029c7498dab01320aec39389970272078c777409f814602940538e931b5600d406c80990d3a1a8c15d80c32092027c0778129036a07bc8bb83591126084c10685ab0b8e09948218439001a1eec1c241b581b2312a094c0d90435037e28080df02523d640da8dab02ce05a47cd8e5f01b2084410dc04d1895084604c850101be04a47ac81b51b5605a472f80ef0a4a4e320dac0990a0204a42928f5901be058c0698f9b02ca397c07794368253037c0b180c32092020482684610132028c07c8ac302b24104182819f205e04a46d580d501a640cc7cd91cf0ad20d043b8916f038d04a604c80df02c62b0c82080f901460564182902f010241340cf80c32092118405e8129206603647cd86892a6904a604c80df02c603e40518159060a40bc561904105320204826819f056e09a406190490102413423080990d421a7435180bd006a4f7c9268c4b208e10e4765904281bf030c8248081209a118404c80bd01be36ac03181291f3603648198035036a078c777821b1c123d64207821100f241049af872c843700d4031923f0e66027415c807884230364819809905762b0c207817510ce04e472f41e381ea4aca0dac081209a06642a1412981be36ac0619049010241342308099057602f40db8569032604a4820812f1dde06d482181e30a96203c3b991a30385078e040904d014e139c3be9044836b10e45878cf4825302048268193018641242b481b701be36ac04c80bd014604a40e191a301ea04c2094c081209a064c06190490ad2018c23082bb017a1dac3b988070fc6153424a86eb0dda10c48289081208e190c14c881881bf030c8248081209a118404c80bd01aa034c8198f9b01be04bc8208341052607148ea876a81bf030c8248081209a034c7cd856901aa40cc15d80bd014e3bbc8d18ff30ede1dac3b98727001e1f8c6ac821b208a385482192db0bd64142040c0990576030c82480bd03c63e6c24d80df208609c46ac803b0e461c9439487570e5e1dc40da8f59010233d493381c31b56159c06a91b7206614041a081472082039c1084081825236ac0f18f9b036a3d640b28e5f008e02640778081022506d606f90430576030c0f182711ab21c8c3da80810132412405180f902b6523c24b412981be410c15d80c303c609c46ac87230f6a02047cd80992092028c0b381291eb2411c07c815b0a025172040c0811eb2058c06f90430132078c7cd849b0576030c82480bd04e2356401d92f10e461ca49338dab0eae1dc406a81c32066159c1a091b720821404097814701ce3bba040c16301be410c04c81e31f36126c350869d0d460aec0619049017a02941388d5925e21c9c6d580d5036a01fc04090332b5a266c817904708ba540a24dc191031e4104108c12f1ddd037e06f904a825305ac09441278ff63d6206fc1e31f36126c777818f04e202640619049017a520c822845f01be03540259033093e1c9ca81902f03f208440348065208e3d6407c81268423078c7cd9483208a037c06a903309363bbc0c780c32092117c138804b093e1c9c108904107724e3c828449f8132312c10d81ef25b908460f18f9b2906411406f80d52066030c824845f04e20aec7e887230422086a24dc09901ea4ae2138c49f03c70264350869d014e028c24d904303c63214777904b02724ce42bc8e5f09be13e427b83f720f9078e24d9043013e029c0528ea32066028c7498dab01321a7435182bb018641244cb87230eee14642158431208e0d9485985931eb218bc138886702d2397c077804f006245dc0fc8fe303c640ba138c099014a027c132827104d23f8c81781ef00a23bfc12e45198576265c392872f006a026434e86a3017a029404f93fb250201ec1328269081e3f8c0b1902f1eb207bc028937d04ba05a477f838f280e397a24dc09f014e0294751903301463a4c6d580990d3a1a8c15d80c3209202f421c849b1eb2146497893fb02d209941388e5f1fc603bc026917726fa0d642d587b68a33126c7ac80a3014a029c7498dab0186412421c8063013e3a8c81980990d421a7415d8c851dde412c09c81950af2397c98491b720a24dc482082930a3209c47f1852923791466061904908720aec031930920a2026434e80a30d4232147778035191a4f7c8229047126217ac9d4449b814602940538e931b56030c8248439013e3a8c819840f10921cb482587b50af246dc49484978a02125a207c0990d421a7435180a504ca09a42074497a8ba411a207d5ad205d086e15d89970435026604c904a8293117482341299c72397a04cc5191b5604a48228099014e029404f80df1f363a8c0a48c4b1f36030c824845f057602f47f8809f014e029475190330af200d405e884900f609941348163205e075c9c292eb2671052604c85191b56030c82484392086027c05380a50252411406f8f9b1d46)) (q (ReplayFast.packedGroup 6 0x148c8c04181a096410c2b39049030215e48268461003e0f7c9e780cb264d060682590430ace41240588e5f003e3e6c06783df279e0844394872b208e1dc43f181351dde3fcc0b28f59030221ac8264211a79e4b4c6e8418188fe46944988d810a3a0fc48008564816302c41a0414988f622e44f6842b1b56031424a4115885611340a48494816314bc000407b817e007c4cb807b0e5241343b880b0810340bc26c9032808f11cc93940018002011c223808081d7265c05f92c081030004108804780020ae412e804701d6412c1fc8081022a01347c740818302410c01d904705720f3c00f8163010236ac4cb80bf086a4b02040cf7d0001011e00082b9008e0fe482540479dde411c825800105720f3c00f83ed208a093402386fb1b561f0c4498f8f0ea2020492d424d80020ae41f6904508ca413c034818120860f3c12e84e7209a11d41268163049e3e6c99b907d09f1093e23a803b208a007400f807d018e063c4f292c90ef21c8c872875710324f34146904101760c4c0d693491eb10936000847505720fb482284650302410c827835d00d20f3c03e81c70e461ef43da899d0ba643949e6904126823e6c7e89033075e18bc12684ae838f007c4cb88931f1e496c6d5418180020ae41f9904a810305ec0404175890602ea03dc0cf003e00d44cb87250e521cbc3b8807b26b63c2421583aa81ef21ac0c980cf003e1f743ef824f0e4e1dc44cb8eed038e36ac15e8fe324b640ca000c0012095001e82783ad003e1f04393899700be36ac00388931f1e212c87282a92529000682481750682007c0009043279e1cac3f187290ee21c8c3ab874b1f36033c15c83cf04ba03fc0b192f11b5605ec7ac818d038615a482692bb1dde04b47048a611176479a000cf9b0302000407b8eee80030ae41f4904508be0fdc06783cf04ba007c0c7956709ce13e4826907d05fe1ca44cb805f1b5600044498f8f013a0a3494a42ff8ab614040c7816304ba48fc7048b2d1eb1060615c83e9208a117c1fb804f1f36033c1e7825d00fa0454a4e80e101d63d647628eef00ca559c27384f9209a41f42ad8501030248fc0a381671b56149c7154181803e1ca404e828d132e36ac44992951f1d05d682482b9079e097400f807d05fe410c02783e9208a05d49a08115232a41340708eef09ce2134a1f4175a092032c822801f02c606040ba8dab1eb200d44cb87230e4a1d5c397807b26b610ac823923901ee03847778195001e051c624904c85ff097408b801f02c6060417f434184ba045a17fd2f11b550aeeae182d88573412c12e84f6854714948da4271951a182454d425fa092007c522425d89ba412a108c07d08e212ba0f1c475095d030e29884a8810304b47ac4047a622265a00fd04b008e36ac05f8063003e41240408f9b00fa160c06181d52682062c0d281a3209a410477781e3079e0fe41f683f3209e4114630904309ce0d6c1da87c10e7a0a4c14c903306e239c20f1c0811f3601f400f90490b06030c55c81d4818702047cd801f2092160c06180ef8a6a12a2073c3c52089030e00f904907e6410c1f6904506b60fe482783cf01023e6c2c193a92066030c0bc8f588187007482280471b5602fc031801f209202047cd8d3d20a607248208157032e414487282a12309007e00f804781023e6c0618e5f2096011c0c0933e818702047cd81390251007e6d580811f3608440d08f5903c63bbc0619043209604e472f84df01ce069482080ef01520264062811702c607241c4801f205d086e21893048423412c0f18eef01023e6c03e81391cbe3bcc0408f9b0186410c07781e31dde04e472f905309be013c10890550239084607780811f36078c777807d0272397c829928703a907e6a4f84f883c702049a58f9a836b0fa48254129a6963bba091c5c7189503de075923881df030c8218bf3209e03b41fb904a81db01744b340df87c6259a061c3df1b5610e41bb848701023e6c06180ed20a6037a076c0811f36026421c905301da099400687370fc621b42b38d3d01de4c040d18eef209604e49fe8e5e81df02047cd8265001a1cb4820809903923ea407782a120a24a1c7c0847d02f2397c826904713c63d62077d041018a018c07740ed81023e6c829904101320314031807d01da058c67a872d05960a34077c8190336065c8e140ed81023e6c8299041013210e4062806300fa03b43ed87d90f960b2c14682a305522064209902f20a2066c0cb904d2ae23bbc7ac84e9208d03b64368567181d037e820806d00de01c4ae38f59205e116417a8906818736ac81980df0f7240cc6d580c301bf10e439887cd0fba21249408b0d04ca09a47f19051205e07b496182af04be411c317953c818740cc21c804100c602047cd87c12752090462580c31cbe013406f80ed208a4ac4777904b07e203bc9848e2720a103be0918c1281db397c0408f9b06b6117c1db8383273a0e1435b84c9022a4ac452181751dde20a47ac81952612178206fce5f005a03ac0768eef20963d640ca930920a249e4822835b08be0edc1c1939d070a1adc2f08a431051030e0408f9b0272412c77780c3208a0fc40f192b3005a03dc8d783c881870d6c1c285ab28de4aca04fd2b31ddd0266231846120a23e048264081836e04f472f927d234501f6051807d22de027c6d580d520660204826807d1f36) (q (ReplayFast.packedGroup 6 0x1c8c3ad87bd076e4394746904103223f44a9a902f232606b40d88f591dde05949a8879d13c902661e78081208e023c822846500d202c472f801f00fa410c04c847507f2413c06387792592007487287231d56206414680bb035a06c47ac8eef02ca093a04cd0430102411c0479045003e4124067842d279e3734395408f8102411c00f807d2906410c0479049019e02641e793cf013f1cac3f188ba813301f404780990a56060204cc09900fa023c12f409980fa023c2988360811f11fc2bb92ce810302c472f904b01323e6c0478dab02d600f4a3c808f1b5602647cd80b11cbe05ac01e808120860114825801f025a10ac45f80ea811f113c04c8f9b0102410c00f809f2092033c047847908f64114826812907a2064c2b481c302c603da047c149013e412404c8f9b0162397c070808f208a46044cd8501024d023e04f904908be0204821835b029214e404c8f9b019e02c472f8045080e007c69c93cf0ef21c8c3de8757273a1adc047856712523d6403280e5031a05940a387092af612fc2c891e2811f007c04f90490102410c9e787290ee2117c0a480991f36033c03880b11cbe01f412680bb051a052c7ac851d21661594212802d00360dcc9c595f71f42023a0a5c065031a0594866414981323e6c04f9049019e0204821801f209a064c2b481290386058c1ef80f682530204821801f0ede1c9c9e740e18102410c1e783d1234a411204fc0991f36412ca3c812c8133412c03e81491b560264238844905590266040904300e2007c03e904901964f3c3918757013e0384822847906d6026405d8d451b22062c0d2904d1eb24104230935705420a6418c90510c86052c28084288133007c038904b209203848228479234a0fc49a58eef0102410c9e78727016a4124065807d025241040cd889301323aa4a9a902e82533a6c44940e18252117c825809f003e020482193cf0e461d2c39380cb00fa50fc8268579125235147ac828d00ca065439e409f8162397c07080e3013d05260408149079e469445f41498162020472f81491eb205a48218045003e03ac21582b88293018c82580b11cbe007c1918eef01c60764826819d02921e1c14681a3208a318427380bf0e29068ea3c904a8293412c1918eef03b241340ce80b11cbe038c03180812086007c03e9049007a03140b1814908c2411423c91a51b220f3c1f8828d245e071a0a4c3d108be0446a1f84e70ea61f149b14081a09602c472f801f010236ac18990450222412401e80c502d605a47cd8f592a4a3cbc39183231dde003c0ec904c8223412c189847107e60bfa040c04b00fa113404680810a5227b2040c111209602041fb83cf07e6412418990450196001c41d845f209e012c03e844d011a11ec23e904d0a52414487285ff2b0a28ac31786668223412c04083f7079e0fcc8248313208a032c00387dd08be4bca040c04b00fa113404683650a660e8a03dc57b095d01ce0588e5f034606a40938f9a807b02c472f835d20960e0c82480c50162397c01e801f00e6411c218935b01d61cc41e7952507c61d241b19483209e04448268855099206049b483c909ea3f8caa2861d040a28e429383a080e70e0c82480c50162397c01e8073003e0c4c82295251eda03ac39187250e561d2c3ab87470fc6044403d8f9b058e0204826943f02510206058801f018a01cc18990451eda1cac3f1845f06ca01c42bc814912520202163c43b0626411469c83411d8d01ee824801f0162397c01e80eb08760e0c1bb82c700f641342b389292aae16d47ac4389891e259a1c1d0492086007c9784361830213da1aec0e301ca470a040c50101023d621a0c01f10d6003c0948f9a86270fa48d242ff888a04b49328f9a858f02c472f816b0ad201ea040c0b11cbe05a407287230e4a1d5c3978081028d0ae60588e5f1eb205a400f807d20864bc4824904b08e20ab62c184ae810302c472f816900fa06640cb904d208211ec47d8e9b010104b609690450162397c00f80c7055a1c8c39487710572058c0b58dab06c2129428e88bf209a003c8df42b988e201f4257801f0ace15dc0e1819320990ab606380b11cbe00dc238801f00fa017c1e784ac825b02c472f801f1eb203940b2818d006e031c096876f0eda1c9c91e805f028e0b1c45f412da08a031c0588e5f006e3d640c6816508e2121c203801f00fa070c2b384ab079e0fcc02f87fb20861c8c39395a70f7a1d2c156812d26c63bbc0d88c60855b01f488d84710162397c3ad9351055a40cc75482a723150ab60588e5f01ca06343ad81470a0201f488d82ff20a2007c15c9041055a412c189904506d60fb48dd933b0b3e3cd2189c18d00ca11b41dc42ff803e0aa415a903305724102163c50122f90ae60668738830306041b18567209202c472f801f006e032c0da91b108b60ae482783e327fd0ae6824818106c606d48d2904704ba46c423f904d00d2565c828845b2442174c06580b11cbe00dc2b393690e82465c82087db0e5e312c16382b91b550b1e0588e5f093250d413282c71f350ae61b1804b216d097621584310746012c6d5424d8162397c00f81b1034e06b47778f9b1eb205947f941818ace41240588e5f003e410c825818103164f3c06587290ee20934230904d0af206b47cd8f5902ca070a126c01f20924f3c39587e30ace0844823886d0856) (ReplayFast.packedGroup 6 0x54a20c6cb592025062e2cf88c8830307440e5920d1fd602ea0a8c6730bb5052ea5a95c4822319c490680530d8204420a4c6c5199201520a3c3291f3904dea288054825b166431f8209041650c420f8030825314d4a214127843e003a08ac67113bd04462cb9619119e40f48b88e05270a2bcc6cf40f780a20e9427894d681e739641188e6881df021414340eba84a2504909805127290386a1283e92425032e1f592208193083c0648b5705e2032a064c0e10192081407585b907ca14c459788fd144103ae06480e12431039e296852f05d50386064820f12fa0ba4aa580cb8592317432e40c9859255bc1078b5905e23fe2058cbd52206312a04fc22b0d8226d204ccee102763e4204ad0d1292a3242049ce4f047639da040cbd520fe01f603e8241047640b203ed0bf047e400a03dd07322a2177489a406da0ea176489b4037a256380421a9146803f3954780400fa09600dc1e7800f0102411c00f83ed07d2412403d9042806f00dc824806d000e3e6c03e92df209500de01b9043011f0f7c4b3406d806e410c0078081208e007c239847f209241341ef93cf0422304c391853b1b1100de00783632362565c91080071f364d2c007847f209a0f1482480cb20a2116c2e98081208e01a4777819d00da00dc81982950e823b0482086eb1126312c5988ec90b8e01447c5406d81964144040904700d240bc451829b25ca26a201bd051001e11fc82680cb0ba6001c7cd8081208e01a401b8741208100de05c8712801f001c7cd934b00173bbc8228081208e02c472f801f006e003c005806d0df5002e00780b11cbe00dc0058eef01c60204823904506be11940038f9b00d2007c1e7952507b6412c827885d20a2023c826819d287e4e7c3a6875303be1f2c3e28411077618bc45186630e2a032405f90331b5609f4adb408f800e463c7cd400f811e002c7779045000e3e6c273904d2096003c1e7918f2a49003e0588e5f006e0204823904508ca007c007904901964d1c02f400fa08a001c7cd8081208e007c8cd800f0a02114c49f8dab0f9a1c9c4cb408f8162397c01b800b1dde038c0409047208a0d7c23280071f36007c82188bf02224134825808f2092466c280893f0f9a1f043dc899d070a183482783f912cd023e0409047003e01ee9e780cb013d003e0038f9b0af201f40f1400b8162397c77780e30102411c8228465000e3e6c00f807d0856002c824800f208622fc088904d08ea01ea039c04526c601b63e187c50ea21cac0498cce801f002c824842b001d00f62bd8c76801f412c0038f9b07e61d72005c42b0102411c0038f9b086210b46d593652085001e00f807d011e064c0059049007a033c2b48dab001e410c036842b1c56058c0e1876f012a002c824803d1b56003c821807d00da10ac71580070102411c1b1853304b901b6047800b209215a40678081208e119c0c980690e32003c821800700e60254a0d9051052a01b4819409580165494393800b2092033c0588e5f003e322a039c00b011e41242b480cf0102411c3ee919680db002c01e8dab001e410c025829b205e115c9eb4007811e002c82485690102411c00f80070422410a003c007036a4112003c00f2086001c825400f8102411c047800b209215a400f8210800f0f3c005803d1b56023c8248569019e064c00f807d07ee001c3b787dd0132070a005c08f0326020482380b11cbe007c0059043008a003c825806d079e0fb4039904480db003c0059043011e020482380b11cbe01b46d580c1086a50d40e9872c80db002c0369045117e003c0588e5f0016410c022808f03260204823801f00e7031c73d872700bd01b603e84552735003e04a80b11cbe002c82180450102411c0478467003e039c1e7805f0e4603848228779001e412c77783f900da01cc8279033003a055c87240e78016410c040896707c222fc8278473079617ac2f790510f4e3d0c150829b208250f481740738102411c0d4888b00e503861f6904a80db01f4149828f052a4104817905100de4d52005c08f032602c472f801f01c2002c777806d026e1d3c3b780e7051a025407b40e7811e002c777806d0162397c0718081208e119c0c98069003e031c38a406d89ce039a005c0eb079e03840409047011e119c0c98069003e04547ac81a900161404a75816100da43342b380ee80db01b403e828d017611dc82882a105364734820400b878a411408a8f59036e002c040904701d6031c1e780e1011e119c0c98069003e433439d85670f9624fc21584a8801703cc0d4806d016201f414680bb08ee414414a82a1053640cc820902f06064f540059510822b031c0588e5f01c20204823808f08ce064c034801f0a0a16d491f8757013a1dac14680f783820cfc15e8fc9206503ae07080eb1eb201b407b81a90102411c0478467032602c472f801f00fa00dc063805f0e461ca43de87b503a61dc414681c3017611dc2399051208a0d7c37d899d0a76198c20a40f7811e02c472f801f1dde00dc063805f0e46003c07340eb811e020482380b11cbe14143fd40e18162397c0b1816b094a36aa04cc163022a38aa047d04b209a023c0709525209a026403e815081c30384826403d8162397c0b5803c81c3259c04cc099079e0204823808f208a0d7c23280690162397c00f807d07e60fdc824904f019e00dc02f801d000e)))) (q (q (ReplayFast.packedGroup 6 0x151442f946f24b604cc4a28a6e8c1f1b44352454587361514307853102ee000408b85f5140e29ac5348a57043e08140868e488beb17d4660460f826604d401680b7079a115c22ac45507f915160bb860902ee1514025941920751516000839b02ee15142fac34f207515162fa85448c1304cc1088017283117d66a58d5c8bdf081452640c1818201e473389a30e5917860018035172917364a293fa8b7f12ac11682828b7308b4a4882b1060d16d61968e5c8a37035c22a953688eb33044768e968737304c66385b50d72087c2dc84750b7e0e6c910851a873716d466386b9043e16e423a85bf18260e6c7f445bf861e3404116949114e20c1c2df439b8b6a05dc2dc82d90f1e20ac4108cc7043e304c30983770b7629a41cd8d0116fe29c43c08a6c873700047339079022e1b441cd804e8b73331c2da821f02ee281c07f810d14ae17842dc85cc8bc30f249108e228b9b304c96a8d01045a52441588a71060e44142dfc31d145116e6298852b095116d602e8c128b23081432b8381127513661078cc109b114762cf85eb2302191a26cc4a912ce54ec7a99020876f2a4c6858c9b2c0e081408589030b7d05de0bd8177076e188466343b782ee1b5c35f8cc684cf081426c4203985a4884785417782ee05ee609805d14dd05de1db81770c462cec1018cc282ef0edc36b91ad0d3a1a9c53782671676334c2c8821f1fa611d408f830f063a2e5c184817702f63302133c001076e1b5c34c91ad0ba6099c2c985b5069e2f5446a822d00fa36dc324851c84cf000453785d30b720d3c9a58945045a51b41338b3a8b73062495f8cc08b6b1b5c1db85d30b2616d429785d3076e4bdc983853527c516d65ea82b106a9164e1078ce10f7e4d622a5c20514c2310435c821f0a9515eeae38888876f0edc31186070af51646085853318f115ee5378cc30d72087c29a8205188a152e32b922d103620943ca879305ca04e416d43b78dae46b42e985290a5e46841db94711446087c83b43b78dae14bc29485330a6a1a648d685d304223e1c2a593dd0a9a2f0c3358355061e29bc6698cb118f20edc65c454d9646535c4a9454b830e06142a2ccc114dd147659f86611671146e58590568a07535c1fe40018a06000228cd46f26b1141e1e483cb005e561a000c9f50a3233f48c886dd13ea000428d86231a36141c663854121ea4edc53c4507a3221b744fa85070002146c3118d1b0db61a6434e8c130a8a0c3c18e851d16e9151637988730f1656a42e7451d860e0d441a980d906e2173a28dc51b040a403ca378507254e3a1a28dc9f51a15000628d80010a3a541c50d83a88a3b000428d89f50a3a234c09991571525147628c850713ea4644293851c8003146c36e89f509da146428391910c46171c00085450a4e156c4ed80f28a8b471c254813322ae291475840018a8a156c4ed80008a8b14a42939254800300042a1c231202114762ad89db1d11146e4fa85190a0e4644292855b13b6138474445198a5627d464d89f5198e443454945078a0e140c4fa8a930216326a283c50313ea14cc57e81051525140e4fa84f5843e003c276c2b128e20d42274ceb7224604341bf837b141a14d452644df84ca10ac2938a1d19ca00c49fd80491bf905b65298c5102da2e0a26cc2011669133e29d8aee8863328c1788507086109c61388a92895f510c255c939047608d4724449f8bd64ebcaa2449b8552341a24cc62320f9125e544940d1419123e517831710f208bc35a40af8b3219246188b6d015d1226a648b2288eb4c5c16c439d8d7e48521c2c5970c3a48343c285cd070a0e74920446d840a2832234c20505ba353434a8790867719d40a3833a88cf14f437a44658cae40da027c04f1a96044ca7085c11831118e2798c6688bf1a64ac8445d8b3256d2229c40d091104b6a17812c882f01bc20b40f981f225e2227d46d0e190cf605b833c889b03d4099403d81b600f2224c6af170d11160d58da6848f091ca62443b903e2c0a218c6e30d2d10be031923288531a647eb43a7879e0e9a20ac6df0e41104e0e787ea877b16941de433d81720cf210ac0510429103e051878c881313cc8c843e983fa0f9629a803e87bf0dec4b343bb880e51ec3c443b9820a55f21dbc40911c10ed6a37815a875f163c44843ab8562003a043c08721fd0e8e0a194cd05f50cee29a833a870b1afc30e90b10b99044633886c128e604421c1c38b0a050dceace8355034e19f21b7cd45251504b6096841886d73acc1ef8e9c86c33a1436a8eb086bf0df432b8619040a2ed2101c203123d0d7648e84ce868352d430b895a8647455c54d4319a7163012178cbe109790b1e16384f115350b1e1638a6f0c2e2a3415682f10d5a1b1c42887fd0dc614c48aa915914a210bc9424313a0d2015217fc1fd18c50bc62928a7a858f13b454242b99582283a156c3952c010a3e1ca828e853711fc77d42999f122892149d1910696527a147c61f20d50a3630e94d284bf3484995425d910e209c7a7424f840a3082126c93d24560a0a108d34b24d20d52106c027002a3e1c10641e383c6119c237912e83c744b4234913e83b328046da83b314f9074e0868a06838f488ca19837b1825070e68185ca836b06d490f8f3483830c1c18582d3210d06d679a855f06dd06c690f92ab28d506a6118905e834b487c21041a3a1ca) (q (ReplayFast.packedGroup 6 0x178201ac393003e148c295852f1696159c00085850942129c01a8349056240ea01ac11704460cfc1aa9471230600d402383cd125601f4016801b288604cc0468e6101e6330400182a1032211bc217403586aa460ca3881170446022c01a845921361004a2181a911a604ca01ac35523060004a3881170da2510c1aa822301163984079819f03524afc22681350c122f2469892d70006395c6c38265006a38d4060846b03c506a672b81a909ce386a1c9c01f0a4614ac2978b4b000216041c9822929220dd40fb8b190c1e100a1c9c00101160d3c08b8bd50956188c34d401f800214ac29781170a462d2c111946d003e0d3c2c0839307cf510c6c54393a8da045c1e786d10c463394591820f28de5014a6b803104ca04cc70880492886000c74a85cc803f022c11182b90726007c1aa42b98a562d2c2b98bb70c462c8ca6b868907f9007e29186c9059e14ac2978117169616142508371230657d400f8b2328de1534a6b83cd0266181c660869526f2384a00fc585094257d45a5946d03fa045c31186d70d3a1a6418383e70b920ddc1f781330572007c22c933308be11d456d831d156111d608b854488bf36d4a538ad488b3045c8308db5227a39a215cc2d70f12479415c9061149e297454888dd14ed0ae6099909915324ccc56782b887df045c66085bf14522a64a328f88872700045a5946d03fa14ac29781170ace088c19f830f069249a41068cc10726161425084a70a362f2c9c88a2905ae210c3c48ed724c60bdc122903f050e083c90f8623079a35dc7698da90b7e11ac21743938a4614ac5a5857303662edc2b2862308fe2c8c281407d9aa651c403e4375845602e43e342238a5a088a11ecef712cd088e1118375047a117c107423d86ea0e741118535072608f400094710692022c22a92d7026a405c7f682df1dd108f61ba82230a6a19cc298823c8727188c84d423d81160fbc10089fd1cf208f475c86230ccd0dd611185350ce614c404583750726116423a8e571b6a28041d9821f203a141c7f64475840227f411d8e7888b30a341f784558d023d4c4008b4c87df510c72b43938a6219cc29a822306ea00041a7839307de187496b8135198253fc7a98d351c150fbe33982230a6214d41ba947112ce4bdc8a583cb0de90e4e36b86bf12ce452c1014375a43e083c14683c906ea259c1c98e3d08a2080a1c9d14b27f10dd690f820f051a0f24a368ce10266111c10a83ee844719cc22a839304460dd2223ced31b1625140ec43758a4e1b5c8d086bf235a0dd42288a3d04062eec75b4375891238f44b34223872619cc22a85270a6a000422c828d0416171ca36849d069e0d24140827b0446259c2e393f91fd22ae4223813506ea057423a4223aba2088a24ec96707de2c2c82b82352159116622a85270a6200043688ce507262c8caae821300921164314849d12ce53646008ab90c7630941a488e9050d1276298867308aa0e4c0008b232aba149c3688ce50426012422c946f026650142ad849d069e330426f8a1d09d2298224ec287127a0fbe2fb8966872719cc22a852704ca14d4298842b00020f3c1c986d10c4618846728b23280a51bc109813325fe012425183ef07fa12743848e3f22fe33049fd8aac8e13149c29886730a6a1c221f7c3ef29491c262ad8a2328863ada1c9c67308aa07f4293853500021b5c244869d0d321afcac8946d12a65014a37837708ae0e4c228813300624dec983840303da0d3c1a480b71f9a55cc660849716222a5a34dc95b15b61a6c6da86fb8dbe24d22dfd0611b6a3ada22ac5270a6a19cc29880010b7e156c8d091b7235a45fc34b903b069211548f68967231a389c37acef704624b5222ac5270a6219cc29a85bf0ab646b43108001234246dc8bf869712e633041a482c30c7647b43eb882d035a3d2c04a84550de72f245094455aaa2115234bc75f248516fe2df828d2136188c34b86ad0d6f24f4a3882828d5b261450e805d17751a5e00086ad293d16fe00085bf0d2e527ca6c86ad8692340481d4697a8861a5a34dc4bf053e2b3a2dfc69b0d7e16fc4ad86950c1a36d22dfc6bf0d7a395c2df820528e228e4079469b80021b5c303869b293e55141a48fef0d2a12aa34dc6070d2a1a5e72b820514723ada34ac95b12162b5a1b6c6bd06d91a2623f93b90c42467a339c5311435199e10082052a9a2ca2331c001069e3ee4920903a88b346949d184588cbb08041028b5685df1b8c177464390020e6e8868c8e82ef2294aa0408b81161afc36b862102f5022e00081770736022ca37813328da217c537863999820d3c4a24521840a18348fd408b800205dc31c90630452022c1cd8a6f0a4240ec1a78ea68c7305dc1cd8a6f0c722b8c65f8105040a395a31cc17701160e6c5378639020a2b9a31cce5704ce113c2a2c21f1ccd148693492bf24fa04cc9a589730056005c016949f04523b545e48aaf15c62b84574821f040a0c747f2439b8736188c36b86990b9629bc000946d02ee0e6c41c81170a420d3c9a589448a430e6c31186d70d3217241bb883928da1a6c0bb811718ce330495f813512e6084405a80a3016e0dc434395530a423524733821f18ea2c24657445f8c46117c36b408b873605dc31c8545045a08a4a36822b28e200640528283011518e631186d727661a64ac885cb07ce536ca9b454582ee) (ReplayFast.packedGroup 6 0x5ac095855f27ce078c0f78f3f22a507be11c87ad2bad078e89d823920bd04ae0148fb50dae1a642e5946d018205ac09585c906ee1a9c8d6801f0116100c1d68a8514c243ac2a08a9c83231504531416b803e088c09a8211016e057e9f193068257007c01491ad006a045c0c185290ab63f7451195d68183088c00f80c081e700a4a368ce102664d6401a40e992ce035c60040c192ce12a410140298a6600a203ec967093e3002027d059046a42ba014c04f000201f402880290da2171c10981ef03e2135c3524029809e01f402880290a4a007c11186d7235a1afca3684e1018251bc1078b23074a04cc13283cf006a287407483c523024e1c0538e2b228503a6000808b0dae1afca36946f026600d48d6812b003e2874028821303da2c8c11183a50d3a4ecc75b937b069e0d24706830702ca05ac0af8d66818301f441c86d70d7e007ca2b80a58406259a03ec04f00fa1b5c68886990b92217a03ec04f00021b4406085c300fa3064965407d80021b44060804f0b86088c00f80a501d230f403e828d005214942718c1f19823ee48d98293084249fc3438c95177620f2060c223003e013c05280e9187a00a4292885f09c62dac3518cc123660a4c74792e3018210845b78bbb1d6e041456240e9987a0e7441c885f28de04cc66091b3079a30d2052c001187a013c0fe822300521494052839d107238444a9885f0da2138c885869f01d203cc32390991c1503ce34f867f21a22d9c65640e98446442cad782990b7a162454940a5987a013c014801f0446259c03e885f1a220294aa28de914a903068d992e31aad02964b38525003e088c8a4801f044612a203ec28d01d1013e0148525003e088c03e804f014a28740608d4b204e3d4c146819081d30f2452a40c18a4a2874271869f0b9e3d4c81340a5809e01f400080290a4a007c111808b014a138c34f8c1f0b9e17d4660893d069e30dc22a8e57020a03c481340a58052149403e927d1a96013c00f8223014a3e9410280c101e603a40c8c839079212a481a40e9814a49f4014852500fa3e940608205003e03a2079c28d01d328e44c240c1a0c6490a052d063003e198a027c4e10002088c05280e9069e03041cb9419011600a4292807d009e20e400f80f30bea04ac5e48141143a0ddc0f187ff03221e3c4108e2914ea16ec53b41e3a3b2064648f8a8c8257283450a8a09141e1b7c25f893481e74afc93e8bc9130a03c656f8541099d030611180a501d201f40148525003e1ab2027c00104460294074807d0052149400f86bf073a1b5c25480c1009e17d450e8a45204608c483840e9a8e20894146839d23e1029603e80010052149400f8223042240ec06b80e90da20294146839d0952013c8f892411f7233047a9823c814b022c06b801f044621ec11582b10b7203c405280b51f723c840ae8cc11c56287451490bd1e7208ec57b40e9803e1b5c35f82b1073e08aa06bc3750d7e17cc36b40c1983e49f42268b6b0b821a9203ec029000246b4a4f954506923fbc81d4029803e088c29291a10ab656c436b802900fa34042f9809f073a259c26b8d43180100a600f852523421b5c3038001236e45fcad8855b12e6088c0fe80d7069218ec3eb91ed0af606b46b1875906e20c2c074885f16463304014910b01820a641bb8bb481d31b5c14685c70412082c41684c51a9656ea06bc001044654dc0fe917f12e625d41aa820d061e2f9c64e8c8308fe330451482d70f12498c17b8245050e083c63385c7206901f681d8001003e14948db917f069215ec06b802f0036352c03e84c481af007c29280010ab60d24111863b1ac61f5c01480d709c2030206bc029003e14942ad80010692088c31d8d630fae46dc8bf807d01830ff460a407d803e00048db855b069218ec0d68973044638ac2fa86f280531a249d7401f8a5614bc00f8223005204d49a58973014602dc25685848053022c111801f00520a3435f86d70c0e03b4023c3a1022e259c885804700fa3a647678c5880fb29241af8a5a808f256c1028a5f06be2922014c01f0446022c014850724422c2c0238967043e415a014c01f0446022c0148047808e01748868c06808f36d44b38a4f14ba0deca0940298002045c00f8223011600a424380470182259c03e83b30c260ddcaf3812b0452087c9688a051cc636b48658fe702d60d3c7cf40c18052045c2c08cc080fb007c1118967043e3fa4074822a808f088c06b84a5011a00641148967043e3fa2014c01f044600a481a81172bce38ac11480d52076432c22340298002045c00f8223011600a48e395e7045200d44b3820307664b548658fe71d2e0d3c5e4807d0b0900d631c8000805340d400fc52b1696088c00f86bd18ce00a415c8b23280a535ca4f921d2b8216d41fe4029803e000435e8fb116963404295852f022e148c2fa80352b820a6c014802d24a256bc19783290aea155c05d8355210e035437940358002007c63391ad04461af47d8852b0a5e045c5a58d010bea442c303852320760d3c1a4857b293e47b43eb85730aae197c1fe8fa906ee23041238bc9092e0974507401f800214ac29781170a462d2c111833f003e0e4c01a89730ae64c946608bb70c0e1b443118697008e27ec1fe88d30de601f60d69086808f4c944b98117079e24c49dc847f270e006c1de8565011a1a540d68e950bde))) (q (ReplayFast.packedGroup 6 0x7bc106829104ae370c12e842516ba521a12ec06100c6000c033847115a636fc6ca85690a66323c08588a684af0c0c12c818915a61092106c0610a5206a40f7918100c6078c001823d084a14cc23e8ad3041a062412b830517021afc4f0822d03be287408589d084af018c0338dc51b861bb46dc423d9aaa2f3c94489931f2907be032806300ce2d2455182591afd06a603080630a5201a40338dbd1b0e0c0c12c814d1bc618ec0d48ad31b3a14cc10681ef205637d20f7c06500d2018c03386ed1bf211dc6f8856912b226ac0f789c68353018403180691b0e019c6de83031bc6053412c85290351078e294806100d2018c03381e31b7a361c1818259029a378c11e863b0353018c03480671b7a4b842b08df9035237d211ec0611b0e01a4031852900ce36f4181814f029a1f5c11e42478a92089c6d7423d80d2018c6c38d5b1b3a04c42ad8d751bea04ec50e41e38a52018411e95cd0a52078c4fb423d884a355403e8bcf1c2d084618b89d2840724944d383151219018629480610112080c299806500ce08f410889551e822442108c06500d21b8c1088ed0847b0194033894d1e822422108c8050f4a200ca4495811209080e030806500d2080c48a89af29121e8c29988031da225da101c061040605fc044806500d214cc7d782112b3e52b411e827f0c4a51a431190c51eb608c47ab423d9f5e08442cc806500ce4ed4afc889f230217247b08f671ec6188c1e8896684231af4032806900ce573c4748f6480c3080c0bf807f010a0224030806500d2019c11185292b9e3d9413f827d04223d5c4a08f6b045a08bc7ad421180c205fc1018529010a01fc111808900ca01a40338f55042226bc84889d684230184042807f0446022429982108447419412c82d306160cc418c421180ca01a40338f552b9e34bc430949923ca25ec76889b2841b51fc0328069137e25944c38ed123ca2184329865713d62f3c4ee42038a52019403489cb125a27dc4db901f0a7a200c43b948c83e301940348067125a27dc48d89b723d20bea0f7c6532121078e4968065136e2ccc4cf41df9b6637fc2ee8dec838f53c4a85879a83531bb44fb415f82be14bc0af89f103520004279852d03be148c0e388812a3222820e3c06500c6042c80581c711b61fbc3b48fce83bf019403188cd111e25442f18fce8353057c4f8800109de019403188952ac623420d3c06500c63f3a0b6d54f04b22c7a0afc9cb02be27c40008065034e06a40b6889509e2226c4b384bf0a764a8c3ff87f5240a278429884db111e50941af88ac82db06a400081df03c613c40b641e380d2077c8ac800100c613dc299817311ad077e03288050ed20ee40ef89690a66235a0efc06905e106a603480651da21ffc3f488e11169069e4c588a1221a25bc400853311b505d63f787932a0105b603280691da245644b4416b8bda31ca0afc52911d6149403280632a7e04344bf412b8a46249a038ce7702723c12037c06f00e202ac05693c4821f01f410940f3a7c2259a078c98f19b902c600a80b081d3087c67e40c1a56e0a2a03ec02f00f902c6013942f00a101f62d3807c8117084c0f8807d84ae011a028c2131421011e324943b0c9900e60b68acc806b01441fe40298a6a459a00fc18506ad005e0d381748003030435f86d7000217cc111801f073a12a41468029074240d2000c00101820e7400b86bf0dae181c111801f0952022c014828d006a291402390b9069e00e201ac0c1051a005ca37813301d200d201cc0c1051a0e74111802907421afc36b801f09522c8c03e946f026603a466085292292259a00bc01701d2022c000801f01820e7435f86d7044602c41a78039183e4afc2268133026a25cc7d88189179235b401680b7130a03c44ef8b7280730004014801f011603040588349069e0e7400b828d04460e8401c80e90d7e1b5c30384a9067e17d426c8967148a011c1328f271f8e37ec0b18fc31c81005e0608223003e0e74254828d00520e8400080b10692005c09980f2802f0004014801f018202c41a78223073a12a414683a10d7e1b5c00b802d283201f4294855b130a28e45dd820516b503a6000802901820a3428c839d24fa088c00f84a9074203a4058834901e7259c7238f2705be415a074c02901820a341ce801f044612a41d080e881af2a4c3068a8c8183022c111801f018203cc311896700ba259c2548a451526087c1d9906f01ae44c2079c08b04460304303810f025616240af816b096e3c0c07987e50dce40c20b5c02904460304303810f0a9604aa0afd10b01e504ae5468029192e4434045410f844600a40608607076d03cea9588250f26247a060c029003e088c04591ad018203cc087854d17aa05ac09593e727c611cc20088d3187e26140d48a230a52510a095c0010446007c01480c101e6043c2a68bd502d60d3c2018bb7080a0d8c6a883a90bea2a12087c3a109523c2c4b340f381ae08a4115801929be0e9c20189668183007c11180c101e6035c11594df080503ce111801f018204ac0af83cf235a1b5c0148bd501e6164c90f940f19c2362c4a988d903be07b40f1855f29be436c7698c3114c236a4a93810f0206337c84b930b132d078e5ea921f12a6100c9838931014e4fc485c8cdf249236a20afd2f702bd04ae06086d70d3246b400f82230116172c7da85c928da) (q (ReplayFast.packedGroup 6 0x7f410f8d191b2e326c8ff8cc682df149c35e86c1043e2cac68c40f38d8213b41a986bd0c4e3d349a59374818b03143608353269613b42bf8600818b1b0427680c5024e33f2062c1b90d8213b40b7835306a21b0435e800f034e4d2c0de80c50b62587cb008c2f04f60e44afc40c5a696099429c8705036e1af436086a70d321b1c42c881701e618ac0d4827b0502171c0cd81f9058e4ff42b785331e1a3d1423091b3033e0a74541862f018a000c09c8d6e818b031492681e7087242120cdd34b04ca06dc78b856f21ae376c864908b0336118400680c513aa1cb2079c5c915660e5426d838f0a620f2425480f2837b3d343139374837305bc1a885390e0a0aa4a7a41a7824e34620b8c1e505b905be1a981b706a21b04276816f0d7a05c409386c10d7a346467e8b1d2b962d0a0b8c4ed024e3464ae58b3682df05bc3608127198d05be0b781b70d8205c48b1812719b105c60b78617036e1b0458e81a702e233da0d3c1b702de2c7435e86c10d4e1a640dc81a719f906e6303862b035207f492f41a9a97601520b7c6bd02de14cc0e4928709f22a6c09a915682df1b0416180d902de46cc125919924c1069e00786c10d3217240d48b3d03461bdc0d341a9a3324e1c0d3d0fb0bb243820b8c6bd0d823d34313817121f62cf48cc41718d7a1b047a6862721f61bdc0d1416fab8e22120b6d5af1b8230920afc32913060964a3e928900fe0c2c0d6938a825b09642cf815102da2f12095d601250901a6a96841880cb04b46b04063aa5a0152030c06122ba018c030861713b1018e428878b0ec60184032806305ae07f402a85350a6223ac7e7897e80cf096419d80ae80c3057c496806700c223fa033c201057e078c031806704ea1e0c8ec82dd020a22d2030c06100d204ac0d3817102de236c46f88d70a76456425f87ff100a47643d29489118614c446682d722f207f456488e482df069c095806302de26ac0b988a082df057c496816f034e27c44e5806500d23ccc0de87610ece47943d889470a19069e295817180ca01a40b887650ec247648f282030256018446d91f912dd05c603088eb034e25fa0b7c17100c223c40af8933025626fc032806900c6269c25f816f037222f20b8c1c7139606a40f881e302e20834108852b12d10846a8c8170841b019403484bf00c6019c1d18a8f168a05bc187865f03724a2451441f1825626dc0f88833100601940348ed10a5625fa101ced112fd07c661589e713e2057c0348067297e27840f7c6bf0c3a30220e3c1e302be04ac032806900c6071c4df8933037a05bc25f89a6838f019403481a91e661d848f2901f02e326dc095c15f00ca018c0f7812b0a4a24847e7810d290104ae0f7817113e204ac0af806500d23ccc0de87650ece47643d882d7068e0d140fe82b7061e527c14585130a2249d47a8417183de019403181f10f221d9c0e3817083e3071c16c412b83de04ac0f8852313a507c60318173117907be292815f00c2231c09588f10a46237c4f886bd11a2386444041c78a460414453412b82be24b409581c70dbe019403381e31e661d843b4926305f6149c4b08b9b123604b44ec41e380c223aa095c15f0256071c36f81e30a4e04b429189591386195c0348063108a1f5422083810a4a323a0f1c91b062a0184475871b1169071e0d4852713ce071c29189ca838f018436f81c711d63ccc3b486e8838f194c4b041a982be24b2030c9f102be14bc29489b700c214d429986e3035223cc4a6865b0a9d06a603280691da21ffc8ec958f11fd05860858c8e80c301a4031806700c214a40d481e3038e36f46c38161293e551490e8ced088a00ac07d864104c505860f88061038e361c031806900ce36f40d481611bc632048ad416180d2071c031806102c237e429481a903c607bc6fa416180c2018c03481c70352361ca118de303e214a40b08d7503c637d410184e71bd637cc7398de704220834a128a388423018c034806724de36f2106c06300d2019c6de85eb1bee16cc6d29399048237220f8c529035201840e38d8703c601a403180671b7a02e405b879b0056098c438806300d202e46c381611aea37d4a848de303e2120412e8dea83e301a40318df503de37e20e3c1e3035214a4030806303e202e405b95cd08fa11e419c8211041a05840e393191ff6191435286bf047a2784116824703bd07c60f181a90a5201840f8896d0422095c35e8535293e1114698425792da018c03394231b7209fc471929704ad09fe033806312da05846b58dc3230236ec12ec4e70405095e3cd802d17810846030896d03c606a4aa28211253e0a1a108c06300c2019c6e281e32a8a370c0d4852903de36e2106c1e32a8a06a4294806100ca018c6c68d8f03de360a0f8c1a90a524a0c29a81e32a8a06a4294806123021084016820d02c233b411e81f10422249a123c20300c607bc6f784e71af108f60318de51bc235c42738991134e14f44c5420d83c655140d4852900c201940318d8d1b1e07bc19a8d8283df1bb410189d30a7626fa0f1c1a90a520184032806300ce078c0d681b31b0e35fc94191ed0ab5078e29481a900c218dc8d08d870f364c644e0802b0d4a1574031806900ce36f405c848308fe168c12389e0835314d429480610352078c35e95cd2b9e34c412c823d060225b20f1c1a903c614a4030806300ce) (ReplayFast.packedGroup 6 0x1661d2898c80a3016402881c9065a4aa41a9405180b214d45838059074a0224138808b0656014434c86f90a6a191c0588d69223611c47d4801b00fe4dec84a405180b214d402c82710112022c194833d074a1b1403e8051086d09c6044827100b20e9416083c1078a0cf419583bd01760d3484a43c5ac2a500a1e0c2c1076b1b14aec42c18b621a9c1608fa324bd0d36195833d24762efc64e42c18a6a0162044c2710112022c2d88617074a1b3442787f119f22a3467184bd198507ce1a780f2811701641d2808b077a0d5429a8fa90cee211c380819588521c12045c6c505da01641a8834d07c90226132827100b21b1419f8329011207349bf834b01163e1c2998c9d2716116c9a584f9030a05e48538f171eea43e4ac18195052a0b02045c0590b620ca430b83a50d9a21440f983c50a6a3d54a00408980b2022c0428089077a0ed41d283d1078200c21e8c0590116022401f83c783fa0f1a018c07d00610f165ce8b89144a1abc93d408b80b20e9429a83c5031200fc59181fd009a022c1e3c5b129c500c64238030878b01641d283290a6a33b41e0d46f007d0ed67d486c523b909c6297805883e714cc02cc059010714b41dc405980b20e942fd83a503e61bac04183cf047a09c41a0c531077109c630b86af0d8a0d049e482711e8e2eb48d58cf886831b141a093f480b3185c2d880591b260f0202cc3a50dd6020c1e78059047907ce0f9825d8c2e06a20f9c3290d5216c41d281f30d82345c1708c2504ba06b430b830b0e220bac29883c083e70ca435483a5076a14c419486a90b620e943758083079e08f436281f30d4e185c36388510f56325c1a088c4876b07cc34e91c12a5e0bac388825d076907ce1978d2a81070ee4298861701061b140f983c195f209b464b434d869a0d3ca0280f326050ef60138051802a0142170cfeb241a0ca468b95c7081e17a210ccfa9058a0ef2041d20d138a0e9430b83c1061e0ca419692a1078a2afc2d88219250a19ec45b8f5501763ea49628083295508664ab86c10d5e1b2c427879505c208642d043c5874a185c1e08329254227146b983c487831b04380867107810f162d88a4125090f062d886cd10a21e2c1d2861712921b1416c92851b260d021dec5571c7d0ee65fd82ea820f041c94295e52a721abc36388510f16563c5538aa1153e2fa455243b7820e1b14aa481fd1f260ddc94295e5040254e47968aa0875357941d492ef0caa2bfa1d4d6272bc90e9629483a4874f1b1461143a58a4a148c36284f90a4a045c36283a505da3a1a1d2c52528850e8e6478a0b28250e7e75083e31d4901b603685d70baa41721cec21f1a310e5e43a8b992a9a2e3a14ec5b1250908be18b87b30f261c7c1a182d7045e472a103c20705390e4e35d81250f2a1fc48f98bf909d50dee24684b3221a289a1b1c04d2b250d7e26193528667070c9554305808e5622151c20b29720152124ce0b0d16497a08cc9410b2e173c36083630492015408c87010dfe0d2419984e109ae14ac18282a324110cce12a91c725720c1208cc6c10b2e172c1b1824900aa57cc4a086710bd60ccc1bd811904aa0d7c58141198d82165c1b185cf056e2504270835f02310dee33885970b9e172c08a8a2d1ada135caf34363869a03648b9870114221d62124c6c10b2e41a42e7844b25160adc1bb85cb0c0e2504906837b06c609221bdc6c10b2e41a412a85cf08a2172caf9894106be0f1c3808349175d0d8e131828886bf336c4b34249973e046494286cd2b4a511caf2411995562adc1248b00822b0d7c08a811886bf284435085cf0b961a7435180010daa3f1426d8fdf065a0d7c22b844b05160a247d494d527d90d7e8e395e705a904663508118822b250408a835f0cda0bb499e435f822a1a8c906809f06be19ec4a08a110d3a0a0c16282ed23110d7e50886a10d3a1c0430286ff287a0cb423f8aca822b1a7408a406180c23f6a1a3c061246d0d16030871486730184385409d80c2027219ac0610fcd0cc6030870e8583018416043059f5a2a6a01ccdd7007109f613e801e85fb498c8f281430a1e0bf217dd46d0d6d0afe086889705b50ae6629862519650aa62158536853f38bc183429d8cb2382a14cc1ab035a527a149c6d51b35098ea108b1904c50a460ab906684ff08f402e8a7a84eb13bc000424b80022c9211eccf3047a33c44b38275049609d42318ce3040a29ec44c8cb084eb09d4671883904dd09d613a8ceb04fe13c48d68607121509fe13a8ceb0ca226346438b4f14f509d613a8ce70b1209bc278820504fe11942988c4e84ff1b9c2de42758c420f02137ccb1190e443453d425da68625d212bd10d1535092e2958c86847b185c671823d0421091ea9c8c86847b14d457695390a62321a108cbfb00a9057e30b8ce2810f0ca40af80a1010d083614f820315ba4434504420394b22b443218c6e83f3340409341f18f5210820f3c4f91d0d0796137800709da08e400740079c4209bc276800703ce224a003c26f06ae51c47de8007043e079413784ed1c422a4c67481e7869a4dd20f2c26f09da224a0f1c96729ca3be20e3c32d058a02c464e938b0c92192c34c9110837b189c31585c707f906e660083fd12cd06a6ae58b56833f0484382419b8d7a05be17680f381e6031436084ed001e14a429286bd0d821a640b786070b96))))) (q (q (q (ReplayFast.packedGroup 6 0x530c44482d5000e4bec77285eb2b65015e00085790696015c97d8d8500021f240ea400581763e1c00240578696014e97d800100a315e402b91b68027004c360920d0b3e014c338870106520d2c03680a700a24bec03d8e2d2a2d01ee9459575013d01460188051153501b6029920d06dd014600986c10ce21c041a58329061e193c9818181006201b40e6807b00a2311a03dc1b71a4a34145818bb102e62e44b09406d8d8219c4327805329a24622028cc5710022b32009c01300a201b403d8f4d01120ac401881a6811300c41a8808903e602c49814089841e063203dc0510026189a036c2ed00a3004c00086bd00a20ca4ae3907b1a024c0c36a8087041e2f52028c0510cf2361435e80010026221446a93031f2e01b436a8bd50cf2361433b8e93041e2c8ca3780c101ee0b541b6961c80db361402888852716073433c8f970d7a4c0c46a86771d26004c83e862917ba3ec41e78c4b001e083ca378c3710fe0d44a3386fd046a42948548dc721463da48508f0509ce086a028c001002647b4aa28d0126fe0d2c2bc907d0c5225cc1e784f100a246cc0b18c4b001e083ca378265030a4d6411a8dc700e2219a028c00123da4dfc4429545065634b4009834b20fa18a427883cf12e60fdc2bc8d011b0a02ec7499199039a045c2888c4b001e375c1078265046a371c03893fa802701b435e801320b647b4aa295cd065204840f84013a85e01b435e93031b0a000400980510b3219dc33c8e9300f602248b583290daa51a40e192ab053d0226028801300da3614a1786bd260619e433b8e9300f619dc2cc86bd000213dc29284d303e256aa03dc6bd000212a40a3828b041601ec83586d5191256ca03dc4db2b9101b60288013095216640188d1916ca18aca3485c910d2488402c806d03920734b0b406d806213fc26d80a480b301b403d40138062004c5bf8059007347b41a584988027004c06d80d301b2073405180510b3202240a380c1050e52b412294670072300c1768623000220e42e48ecd07cd00e60db8031061e0d2c24c808b0a4a0e5401c408b806252d41cb4089802603640e680a700a21664018808906520ac41a586f909322a6c58181051896487cafd8421011614941b181e681171a8c28a8d30811316640448623293e1af463d957918fd022601882ed1a322dfc0934013a85e004c33b86792c2e327400b8d8502de1c0a009c051285e1664045808923da551419580128117416ca17814711ee351437f8705018a327442391b3030a19ac798828a81130144044841d000a067a044d05b03ba16640188c171a8a1c14a50832d069647448f7802b03f62f8c2e781310a6e58940c1832280a300c45bf805108c6016668c82ed024d01460e581d12c2e416c2cc852b0aea23e4aa2862a806300c42d8807d139e039a018c05900a201f4073820b0a5614bc29683a50d8a50bc0a3808b0b0215fc0e581d11d1e02240ae82ed022e3884079902900623272045c6c505da016403e80e706a60d5c1628371038d0226028942f00fa01640a385990a5a0e940b6821903e20a1c82d82af01121c0c1aa840f002d02267d386fd0b0901f6088808b00b20b1403e8371038e0f1a03ec05100b20444044807d01160cb45088fa9067a0a6c1d280550a6a57cc08386c51f260ff429884f8820f014402a853500b20b141d2955107220a2408c8115020e05242ce87068117044403e805100b2022c02a82830516115c15c408b8d8a022c8ee416d8cee211caaf94d48117014402c82091f0e0444196832b011201f41a5808b003e0734459828716a20da4474408b80a20164088824d074a273c30396010b6240042e28c2f01160ab429b411181120e9436292012aed03169bf81f28113014436086990112580408381fd0d4e497a044c05100b21a64360810701120b141b883a50dd60ddc06283cf07160e441ca823d2b761b8c2d886cd10a21eaca268664818b014434c86c1020e171c3628c2f289e0e9a044c6c50fa6014434c80890df219242d886cd0d8221443c5952d020d022602886990d82041c0fe86a70112181c92f408980a2016403e86990d82041c1d28c172476022432382090b9245f4455844b018a14dc26d87bf01490316362866b23b901f61d286c5065201f417680c4820f1b14b07805480fb014402c83292b8e021c1d295af240230940b695b1236e0d540d686a11f560c2c151841706e20e0c80d405980a2016429a811117f614c42d8807d020e52ec1db410780a2165c02c8535022214c403e85b1020d04460288195022205220cdc26d289a2bb20cac0510b32044402c808b139d016602c8051074a015403e81950b3257ec45787a9234e0984add419580fa0e945cf95890539044e6708ce52212509a03ec3b500b3014403e8055243e0164028807d00aa1a9c34c83a50d8a0bb41ab95bf273256ec5cf819a80b301640e5813500a201f402a81cf184e1b0435386990d3a0e9436286eb243e3384a3682ed02b6003c8e08113079e08f4371819b270a33bc0f694bd065606520cdd5bb060a3af2089c6c505da30bc31581c31ef23c6c6ef81131d1604e40b48e9680fb14b402cc07d00a2016436083a5029247bc04481dc8117181cac88c2e81131be4362816e80fb0ca40cd40598b621a9c36380591e6e21443d5869900a25524ac481fd0a6a14c42e783770751) (q (ReplayFast.packedGroup 6 0x2bfa083c52700b90416294805c813b149402e40618a7a495c29e90ab22d24ef4849956d06420c7c491849300c202743e8923f26a2407c285863109821042079c1430f41039e66292571725034e06986c51e7a18b427e83a681a7039c0fe86c51e7a538a02ec05d0a6609ba018c5330061033693b88510f3e38dc06690e2808f16649da804706ca106c00d81b10c4902561bf896680bb29ec576805d047a0254a988be481a3005c83d40cd8cbe062a04ac0cd012a057c6784095819a33c45768c1b012a091a066ccb114f6443400080d109de03344b3805d14b1034606980d104fd034e066896700ba2992068c0d10002033427b80d314f6041457640d3819a259c069854105b21e4440b956d0a62292a069c0cd01d90346066896700ba29ca066c001079e13c4279823d041a080c06880cd096e13343d588130fca1fc48b286b30a8244049e384eb0ada15ac1508923031e033c154833881a3000427884f30406083456e8a651d861e443f68b5f099903368868a7280e301c430b8bf480e301c406889bd01990346066860701a22afc7e540cda9c607f417580cd0a6201f2066c6171a2a01c6068810701a6044c18b80711196033431786af046e0af4079411380e22d52088c61715f1034e083831701a21abc363833710de216c3d98343052a11bc31788cb032603340698668820f174c35786c51e9a1b1c427879517ad03ce37891870d6a11bc334819301a7203419a40c9964646c2062c16700f1030668786611a2902962e984f480cf01bc5e78066813f087c09386d51cd5025617f94e281172c6c1ed839e8113328456b80892a9a2b92044d1f90f221fb42668089096e29b2044c643199901fe27b800080fb014c03e807f17f60522041c5990d8a0524315833280ff005c03e80530ce2586482d807f234a4c7a03fc61f157d01f6018806280730b4412d40318a6a00c401c807d0d8a032402a81fd00a6005c5ef859920d651a40e18c7b18fe338495594b10a3e19dc29a89e880fb014c317816300621b141328bcf04b20284035948705124fcc3138fcb00f70ba48478ddf2352003a035c06b00fe0214111814f029a0c6201cc5290072015e29a82108073185c0188bf5283a00e402b80718f5e214c8ae40578c2e1e7caa481fd26462eaa01cc6c50062032460d86cd10b61ecc428879f0062015c5e9803929c5015e366885b0f6621443cf803100e2015ca71407190a21eaca26805306ee189400b8599022501b6297808280cb2ebc6eb83f51405018e30b8f22804f0cec0324017804e14b400b4057968e2e8438e8be4802f005c01386a70a5e220c17540538062034201ccb2f0e3a2e32013c017004e185c64b80170d4e1b2c428878b00c6005c03e80d1004e1a9c365884f0fe221443c58c8f0d82149c63c8c9b190e0bbc16b853b27de07f409b8c0a804f009c00b86170072084425b8cc28073014c00b86bd0c2e009c01c8ce30a523262029c053002d00e63538699097200e425c86a70d9621443d587fd099633e437186a71e6e330c62d843322b1009e00b86170d7a009c29a8c98804f005c30b80270972014e353869900731b2c01c8850804f149c34c802716be507401cc78b0f56132ca7482d6804f149c6714007800e25d2012c0072b7d005e35e8ca70d7a095c66840138ebe287a003c3292b8e001c29181cf03a2004cad78701065e005a009c0050652004a003c0050652001c00995ae800f0014194800708261c04009c1f30fa5001e19493431ebd001600086bd1b0a0014194907b2b5e47b41a78579000e13c46128413262a3ee404f86bd20f6045c00086d507cd001e35e80052b5e00042bc8d85000e1494612400780021af483d86d5126d001600080070af200146c286bd00260094013849900720d2c7ea863b0a523ee2013c02720fa001c01e8005276e009402985c72b65014e35e8d01110a4c0c6254027804a00040038579000a361435e801306960d3c36a91ed105a34041578fb900a606145ea86bd0b8a009c1b382871c5e1a92029c001000e15e4002834b0fae1b549db81e2804f149431d4025800e00140008013004a4edc01e8967004e01461498ef8804f1af400091f10742257c26a926c804b00040038579000a1af46808885004a0d2c36a91ed0fae02540138b2301ee2a2c1ff40278d7a4c0c5ea4025800a0004680801309e241f43038025001e1af444293032b36312ca379359046a01c2012c12714de2a4452e8a891866293a003c001293e0d2c83e937f243a00146c286bd002608ac00380250c4613c420481d5030a14a41318287041e312a012d49f0696001c9bf8865293e0d2c83e8005243a08ac9bf80252196312a012d545000a221435e949f069641f400080071c7e120442e95b2800f551490e80050026029c34140059b0a1af4000920d000e5514a4f867b26fe0d2c002907d25f6391406d85ed0bd6259c6cd894b01ee312a00ad56b2149001e90686bd000e49040138d2d002a1c0461d834b20fa4bec2f9896723e2366a00ad20d000e49040138d2d0d7a4c0c00094770026528c2bc85391b0a06dc33d8fef0dfa17e41b98e930aba0a142929589126e0dec1ff83771d8e0e8a003c0010af2361435e805723da1f5c54580070cfa4c0c1b980150daa014490b811707cd00566c2800700a619f2003c6bd0002009c00a8025003a) (ReplayFast.packedGroup 6 0x14bc1d2805d007e0044031801f2ba6015409b81fd0c05007e01c803f0022018caef88510f5601c402a81370b3221a41e7862f0c2e007ca268407008a4ed482d866f24fe4ab4635845b1c0610d42168052807303fc0238043002200e43718063179e50bc02a813719c214d429988d92c1604aa023c04702f2010a023c04300fa14d4021814f0dc61404008805500c62f3c02387430c0e14ccb05928480fb004402a8063026e010c5e7803900f9007e07f8501008600440318bcf00aa04dc1798163007e51341bb96010d5621443fe8ed11ee205040cc80e5028a1d6c91f801f0a6a011c04192ad0311020e5e78535243e357c5698690803f018c01f83772c021aac427803f2ba61ccc031801106ee41ac02284b90dc601c402a81370b3221a402181630d8a0bb400795d503d20fe41f88331003e560c1bc835b1ba901f6922818880e3004402a8063026e010c5e792f70b3214d4294803f034a49fa031c25d002209640218163007e1b147a686270a521aac42b877500c62c4c03888e301de043a038c1fd04b2099431782b705860a0412190cf0692474c84740638d8a00fc7a686170d56216c31382fb05d22274090405581a6010c01f80110d8a16645e78055010618ac61881dd03860ad45784043877200440218599007e01c409b95910a6207f4303807d00c501c601f86c50c560044021845d00fa51a40fe89670c3600fc031c9710d55010e1a08062807f010c30b81a90086185c00888a902e6039c2ed82590cbe00fc298852700e214b49628a39025a31c457d4071807e010c29a8070807f0044073859f04b200fc0218b2314fe14a403888a90b3e2c8c53f82590c7e553c08893d10a2e00e2088c2c50c223ea201fc011007e0532073c17301ce148c30b804302be04440a4831d1755052630b8b1519850446021815a81cf010c0b986171a2a010c357805d0022167c07381670a8e044461c86c7244a214432f87fd02910446021831d1eba04420b3c6171985039e297804302e6004430b805d1472039c8ae84bf02cd05ce008807d157e14c4b02910f0a4a14720b3c84f22ca21443fe861700ba28e428484070f4e197c4ae8d1480ab487c80d40539b6208d46e5404397f6010a008c01102ce14c4108401182ce00441e38043a90a010a008c1670b62004429a89cf00a900462d8805302ce1aac428878b0302004402a81fd02e6060a008c181085616c400841838b6209220c0c5b100a61aac42b882b17de3284a2d8c9a82e709cc16e416d8d861ea20b3c16702da05cc295806282e7056c0b6861715f2014c2d8927710b2205c7a4920f151905be1f48bd882db14bc30b8d0f020a185c67c861702ce14d462d8f2b26cd059e029815f8c2e34520adc61719f10536141825f051105269b9957a82472da45c2412197e208bc686403d92ce4d8401e8d9a8233001499c411589e60002064c4bf278e2d1443981410ffa154c6e7408b8dbe14f45bc88610d1e2c9a040c4b91ac901460358d548097179c2f886a48027436486985051edd002e1258571049613cc27780510116092c028959b2a8a197c35e8703019213bc2798523022a4884009804b2b5e252c29693c1238e002cac6907d06920202025c523049613bc35e8115002601440258c0905ce0b240914115849613bc279838503dd01461259545019213cc4b380510daa389c6cd40518496551435e80c909e6259c60495af00a2120471640c98afa092a032c10d165d012e125857d09e601947d98feb272e509402584f300ca3ecc7f580c880cb14bc27784f312ce0194028808b8a5a0e82032c4ef022e012c279896700a2171c045404b8a5a048427784f30096045406a80dd01b2029c0518149272e46948d893bf005a541c29784f312ce13bc291815b02321b540324119a88604620a4c12109e6259c025811509de035406e80a300a20e84af391c72472250429794170262002c045d4430115002e4b386d5269a08c40054121809604541628b24822b012c24d811500020b3208ac04b0d7a13cc27789670a5a15c42be9545022a21c42408d4700a2353cae495e7196d0456508849b0d7a38fc94b80ba80970a2c296852f0a560a0c0258115022e08b4257411596963fac14683a110162d2c4b38feb235a148c35e8c010bd614742f285f323da367ca1e86a4809714ac29685710afa487408a84f312ce148c35e8c89181a014402583a11fee1b5462541158afa13cc297852d0a56148c7f589410742045208cd4f706d504564b386bd00a204541978e2c822b259c0288fb30d7a3d0c08a8cd70daa17cc62541158d7a04542f5934f17a9045608a86250d0504564b3862919123be2089c52300b9040e35d924a819b204cac58b0280c30814721404381a628cc069961f00861abc36388510f561664189862506ee0154b0f806115b2149c0cd4061ac3e1e2c2cc831300fa50bc02a826d195205240668b8d2b1e19d4597404381a60154030929b0b5e3192008c0532ba61b1c42b882b10a2085cab2826d15fe2bf458294e3296e163c11086610d62420c02181030bbe38dc0f084bb09720cc494280110ef6195494e863c80c3034c03086c51f260ddcb0f86cd10a21eac8e4826d15cd0186069961f12ce014c02a81130dc21abc3638859102e213c8b288510ffa1e2c65482d90a5a323c9b68061020d044e650961f04da))) (q (ReplayFast.packedGroup 6 0x396022894f03010306072806300fa54c40c040818a66011429781050182046c03686e30101046e297810500da14ec07340518a6a00a40b381050dc6153c028408b88fa21f2018d21f006101ee43e93c480d73efc00785dd265d014601c80298a6a0144014806b020a0044370865110c61fb40b7944d008901ae014801100a2162c328809d01ce1b8458b4051811600a4132816300e20284028825900d63d3417d8627280a021c03d408b8a5e041403186df0052022c29a811b04b2419418586a1061e3e84036815f0cbe119a08dc0710a6a018c01480110b16046a045c06d00c600a4008808b00e2162c29a80710237020c206819901cd022e03181410dbe00a429a815f01164a2432f811a811700a429a815f00c60504187808a82371bbc43040c9905e018a04bc1d521cd00a60828bcf00e20304014852f012d030629a8082812f103437091750411019e8f291650b3e01b40738209080e191c945865f278e018a021c06d0142176c0648062802f08bc089806703ce14b4297809701820a0c1228017028e010c312905b071621f2021c113008605e4038858f0dc604dc7e040c18182025c508852b0226019c297852d04323ea408e8a83248e046c041411d845e025c060811300ce1664312816d0aae26e493f411b80e206a409b840d1d5e182c00c802b023503061178097142214ac033852d0a5e106408980710352030410d8147026e04741628139049a020c2068ffd20d9047604b8a1100ce03045e59576818307440e58bcb017609440e04097843207f416e87910fda14ac08988c50089005e117852b002e044c033852f0a5a08647dd8185012d019e296852f0182080c1178219018206f405381e7094214ac29781170a5a54dc0a580b927d2047422d82650ace04dc33f8eb51cda04b474f85c70472019a096c439001a4a4443640c182f20474038858f008614ac29685390aaa067c0968137087a015c5bb80c0837b14b429781bd0407009404b41bd82f20474038858f03ce128405c822f0a5a04dc33f81bd0d3e1a642cd93350226069c24283ad0d72080c2e886070bbe20a410b83af0105080e1f58d52837b12842e78af3071612140d38112823b079c25080a7045e14b429782190a56166410181bd0b9e0c6c1cc8e2b0b0a0a2c1a7811d1d0d080e2aa847b077d06f611785990406553c0f384a1014e14b42978097037a02ba101c0b7014e02b460e41e782f218ac0f18066837b08bc29581fd043206f4835804506ee529a0dec245043207f41b881bd05ba15fc3c4835524c60c3c17b804682db08bc297852d012e051c82d816d10f9051e33f926f015d025e10c81130a56005c37f8703065a057417681171c4a3a242828e8308fa080a033c22f0a5a14bc10c8067022614ac00b8097028e1c0cad786ff065a0574123847d29e621f20a3c067045e14ac00b81130a5e08642ba8557030a051c1108d2a830b14e40f34097845e14ac00b8fb50a5a14bc12a94070d42166411e85710ae6025cae0818523821714305423d845e14bc295801704aa16642c381130dc63ed429682192b5e182c0fe82db0f1204b4224871680cf08bc7da852d0a5e08f4a3494ad00ce02bc9cc8242848f3ab475d85051c61090e295852f0432045c6c5423d8a5a14bc10c81370cfe14ac0898ebf00e2501c0d39147081a020a117c52d0022057c0bc82190a41088e17e878883cf01f402388b101cd07260e48e8a839b07bc74041c9839239fc91081e71d0107260e681c91d0a2c2c7404221864a10fc0e0421b802e0b844ba8329010e0b0c41642198a5e510c29782750289075687885051ee5036e06d8c4303a9084626d8000841b14cc03e420ba3ca0826036915901cd043e27d8ac70db10156238887c80a7043c029853b00a9080e3d4887c83f70f3c24a41f3879e0e1a02fc3cf00bd07c61d8896683df0f544b341e987b2259a0f3c3db12cd078e309896683c318644b341cd87ba259a0e4c3d312cd071e1f0896683870ecc4b341b18a02131a0d4c5010849069e280842682bb14040ae41558a021e6a02ec15500b9069620f805c833f154402e419b8ab201720a9c15300b90666359883e832b188424f407387aa01ca0c9c599052d009ea17802682a322a40a8418f871e0d7a09cc0a7081d01ce09c807282230964a2a954f162604444a1941e831b0df44b3418b9256387409e823f261d06161fd83d712cd03f611c8e488193197c06440b381fa02ca008c0111a25033600880cc830700441ce418180222a6a0a5c011029505e60088d1882e700445b2416f802257a20b3c0112bdd057e0088ba882b700445d9414f802255ba0a6c0110875052600894b4828b0044692413780224a3a096c011120104ae00888f482430044ad1410f802232ea077c01113e5039e0088cd081cb00445fe40d380222c82060c011188d020e0088c6880fb0044581407180223472036c0111a09018e0088d2280af0044636405580223352029c0111a11011e0088bb0808b004465340438a5a00fe0089166804b0bb40124029802200a201cc01116c500c61c68442803f030468540118022015c02140118022007c021803f0c2e1b147a6816f1a2900461d2805d006201b401c8011007e185c3628f4d17562fd418a94ca8073004401f861719ee477c5d340318c2e345400fc0310085004602180310086) (q (ReplayFast.packedGroup 6 0x2a0454a8541198d009e04790c6802300446268a868023151c0084023a00a08ec84f40118a7a299a006c007107212a2003c087001a0044014809d000e03e40b3400781f2039c00380230a8e018a011c4bf0dc621848f29165000e008c013947500c5009e20380a10cbe416c0388ff50105004607280c10299003601480b1005214ac0318011001a00f4013806d182201a401c4011804e011a006c0290a620034008828f02be00f4013815b006900460148531007a009c0068071007e3e64008858b02b600da020c0811a8900e60b9806d008e018c2db80e6804f00a42988026806f20d403180e7097e14fa013c027006e003403785db0cbe167c31f802900a22b2403180e700da010c20a81a502be50c47984027807e04ac03880370dd221843c991e500c6039c0138a3f0105009e0778026806f0034014806300721b7c2a7958f02421e24033809c806b019c4304017a07243c2006c0290142039401a8017006e14c41ca8c5300820034a6f8c6b009e1664a17906b20b650b41fc803d0a6613146a58054809f0394020800d006a00a400b853129be31ac0bc86b9026e013c020800d014200a4298818f08e206a401e4041805202840728035002e00dc1ca8179008204dc0298fff00520e5402080710b1e14c401f812b075a1ae430385df106e20a2029c03501ca00a40508017006e0e5402081370cfe14c40bc86b9009f015c04e4041832641aa006c00d0052028401a80e50cfe005c01b8be316da14c429980af04f60bb4432400d8142039401a8017006e00a41ca8c530a6209942d58179099201742cc942f17c621a40ee905b285a4ab413d803d00a640e40ef806b098a14cc163804f008247748d9887d005a0d6495981f3107a1ee4398800d20e21774899406b806a028400b803700520e5426e81b880bb02840728035002e00a42988179026e027401f807100521ae40298057031e101c0644057807e015a01bc1790c56078c30a80f901f500d6014852b006a03940508029025e0e54303906b026e19fc0a585d0806b00a4050812f0a6203940bc803700ba197c09b859917c607740c9905b10d2487c67092ab03da14ac04e887d00aa02e401a95eb058e01448d982ed026601aa02ec12f014200a4072805d0cfe2f8c90f8037032614c403b92ab26d6022c04e4077805204bc29880e516da028433f8be3177a338490f859902ce0e544ca809d0dc6022c337927f18d602dc0dc813100ee2dbc163405d825e00a40bc80e50d72028402e852b01222f8c95681dc812300a4298816701a600a4298801b0a66024202ec029025e14c40b380a1072a039402e881d0a56110c014814502f10176014812f01ca028402e852b029705e4072921f005214c40b381458d72034e04e805780e2069c0299039228a332c206805680bb487c01483950a62416c295809d00a640e402a914f225237fc21c805c806f00a409780a1072a0394835867f026e05142e880290a62487c06990bf25ee0b3c21180370105034e89580290a62034c211914700ba00dc21690db22a1017602e802881a700a429880b9014e02dc7c1909d07fe436c88d80371c0209a4069414580520e5483581370cfe44ac2989523228e051490f83cd08e645442168082828b551c014412f81da060207dc4a902e644d40e180e681f314c401440e5816200a2050c029014202c629880068143018c36f80110052119402e40878a6600a2040c0b52405009ea96802680fb28447d487f680ef153c06940698a6a01f2022c0fb036100a60738045221a0602012c5870b91001e00380690101001e0038069028a53e2003c029008e020c0128051000e0b2401c807d040209e403b95431a65001e15b8007029d00a6043804700e200a4370806923e900a60148144810f011c05082fb010e0ba40c1800e810f02c4043406980d200f6082809d00fa00f4022406981ca00fc0af816701f201a40238143041901a62cc863f00d2101c295820b0f1103e607384bf007e057c2cc81670a6603e431f83bb00d103e602380e7097e00fc0af807d0446039c01f815f05ae07f45f1852b00da05cc408403d821a55340734013800209d400985312029004e31080010daa09d407c812f042256cc8d28531000a00f40098533013a21949ae8096802704bc3108001042214c436a8005007a56cc8d280f904ea14cc04e886526ba004a097c00109b6000426e853300021b5435f862104ea56cc1a98531234a17942f9809d09a646bc0978ac31f5a291404b873f022706cc3bf40f980021b5413a80f9014614cc60140f9814e188400086d504ea1afc089907b13760844ad991a51e86027416880f90221052686e836121e23c54614846b033a139c071821d0689044e31086bf00021b5426d80a71c5a56ca088c0970027023c00940cd839a39fa02ec5310105009e0608027064e01741858259025600a404e8107007e0332013c113018200a401386a1020e0444095803f013a03360a491f4804f030403186df004e01c403680cd0022041c01f8845106e20c4439928d02f25214073817304ed033607380290dbe01c43288837019a0602013c259004e3e1414182c50692054427686271f1d051e3f181fa818300a4060414183fa0afa09cc1a1139104b67c6914d0a0a450208ecdd91ee605a4742411ba1aa07bc86e407780ee0b240a78d2704f1) (ReplayFast.packedGroup 6 0x14023803d001a03441c4805b00d22cbc5c6958f0f124794083800d136231e2034c047021a019e16c87910fda2314083405b808e0034620810d2a9a3112002c03d00ce00141c4805a800b001c033842b000a41f435e801b001a000424c83f7022e3ec4a218e7f07ea4de2033c047001a019c05480ab015a26044b18107028201f2033c00700ce1af47ef832d00d2041c00283571f520294ae6829b0336286462f4069800e1af47ef830f00d601a4487406b80d2011c00680d1171a3104079810680d3001c023803d001a034435e801b17d604344c08c7918823f7c083830f028614ec4b5405b800e011c01e800d01a21af400d806917d604344c08fdf061e016c00386bd001a011c08689811fbe0cb403380d100360d5c7d480a52b9a0a6c7db8c9b143205940cd815d1ee501a60038067001a41f400d811706c1019e003907d001600041fc901508a212c400386bd1fbe0cb400680d100160a4419e94e506ad016e00381b7000a15bc08388130f3e0be2023c00720fa006c3038047001a034455a86e515b2553402d806715f239140528afc80cf001c0068ad9096e002c04a8823239202243f288e715762bf202dc0070036003497d81f91b69011e00d8ae6807b001c00d803d00162bd201ec00700160034010cc8f021a47e43c887ed099a12dc65c401b800e008400d85350009006e003800d0042073c0db8001007a323c5308ca900364bec9a58c7919361504092856d1e3220549b0808121da1e647888f1d0bba040a01ec0070042073c006800109ee011c00392fb0c46016c25b803d00c72a7454986fb1519016e00392fb014a331a02cc54119f9013e0068c78808f07940034045801a05844878c8e8037001c01081cf003500860038059000e008402292fb022a14d41a98357054e058c006800125ae4bdc16591eb01aa06240829507009e4ad43bf887d108232ac04b800f008e08c404c4047801e3e3c11883f71b464bc48034021800e0794311860725f614d40068105004234040238a6114a2093c0938a88808f001c01092ed06ae0b1400081e50d9e4624ae6800d01a23ec41fb86230a6a0d4c1878fad008e03fc02781871ba61464003800d051242d4122887110ea14e45bd8f7716f90086003810506ae079431180010d9e011497d811506a600840c480630502016c7d681af1715016e33f90390022404487e8205003d00860038115020a40e400081e507f20fdc1f8862304ca4bec1a98163001a013c95a81871956008400780670a32016a033c007022a40e400083f70c46003419f80471a823c3c2b480cf038a11846478cb50ee60e040a34063800e0d5c02292ed25f60d4c153818904fa0214a8692690165016e81c80110a85011600392fb022a0d4c0b1800d00024afc03180d102a60c04181903900ce09942dc81e5001e1b3c31183f107ee0fe40bf817d2ac200847d68f451646004402285a9211a377431780c700b5019e003835300c60c0c0a9800d01a24bec08a853506ae0a9c03a950d0b4a4bdc03d4063800e0d5c03380d5017a029c1a992fb00c63404007800120fa0fdc24c8bdd25da06ac14892bf022a14d408281550efe05f401681491f5a21f46e98a5080cf001c000806320fa0fdc97d835306ae0a9c68092ed03560a4495f8535017657340bf817d1bae3eb40938a4e80c70d4c1ab82a724e1011e30383f9008d017600383f707f22f4202cc00d000214bc27b4055801a1344a268105288501460f48e80809f00340ff4047800e3f642fe86d502763cea017c253048208fc7264019800e000436a8163001a045c021893d0da60d2492182a5003200ac01784b5183e2bc4027823f1c3a3a4473a8a2905b20bd43c88e310fda05644c484cd0532011c75d404f800e12d40b1800d022e38cc7288e4b037628a416c82f50f22387c3f681591312133414c8e59008f064452b4043a2c200fe11f80fc8053001c00086d5069e3ee4a3b8d8a803701fc006c0070002136c0064013979a2a12006c007013a006c00980010daa14cc2788275001a40e401495b3234a0f2c1e480b7005a27240884029800e0004278827501850036003800109e2006c00986d504ea3ecc31495b30a62003200dc0070002006c36981e48037001c36c8275000213c429984d3013a14c400d834f01b646cc7dc934b023200144da8043008e00a401f4043a34a46c4027802d0271006e00380010a62134c13a84f100a612a4003800109e2526c003805900021374298809d04ea13c429991b11e8600bc00d8fff089a084c021877f035a028c046805101e20154575846c80a3291406f8e1c8087001c02c800109e246c4017801b1ffe084c13a8f43089a38b426e809d2b5e010c02e8051011e449a02ec18b00210166003800109ba14c404e853309e209d405b81352936469414d847f009e272401683c9284a51bc021818b1489010e0788011008500a634285ff00b200a466381251e763c1c11b8ef480af001c11589b50d3e537202ad025038e4062023c0df008d014e90d9242809f013c02880df038e44642828f7e80a3037c0e3911e809f076c047812c808f023c0f491168087447c0e3914c807f00fc04781e9222900fe88f81ef226500f635d812502161a343aa8797027e3c7c171403983ae2af470340379c8a001a01ac0072482391448c4027a4422c2c01390c08053)))) (q (q (ReplayFast.packedGroup 6 0x3dcc008802f800e000400c800d20fa464400d805d04ca00ec00b8fb7018e017c392872f0052429424d932b018a3762014c007001a41f4310956b047631540f5900c802f001c000800d20fa18840058ca51a7a4294ab5823b27d24032008c00100320aaca8f400da1de005c00880190019009600c801a802f13dc008c011004a136cad9401189b6001c277809d002241f4ad980070d7e389c0ca86ff0e020f0c08940118032004400b4015859a0052012c00709de00649db8fb3223a43c200cc00100523edc00c8ca51a7a00948524029827a17f493e8e84804b55ac11d94772019006600390ef09e603b2006c00724223a1400c86db0dba1afc01290a5001a188c5468205201a51b4ab54025800e0004005929728e204d4010cb5d2249006e0008a172a35006600384f300310036ab5801b048208ec05c90f3201a04a4006401baad6090411d90f3201a04a486595b30be60f2a00cc4f7002714bca21400d9b32432c08d40058386334a001c001288600e2000c001001a004ca2180352bba13445738005142500060128019006a00340099443000e0084001801300360454006811700021b54911802f0fde0d543c9802904a608fc16b4021804212d401e9414805f001c001800d0026045c00086d5245600ba01ec013008d0086003801b022a004c00080030da6014c7dc89b48033000c009800d069e48a401a944300420064aa68ae6804b0ddc0128035800e006c08a800d191e004c56c8a61100231e2012c0070006004c006811700021b54a21804f008607f4012906b23ea05c46be8ae7057e041a012c1fd00490086003801b022a004c006802115e90096006801328860b6c3c887ed118a488c0838ae7198628dc622401b806a0094009800d2886011400d803d2b2a041a00dc0070006011400086d5004a00fc00680132886045c00d82fb008607f4a5483df18be078c04f4045807e0114aee83df012a316a022c00d0026510c033403f802603b4509402580260034a218025006a5774554820106ba12dc5734035801a00d2012c00706ee00340098003004a510c08b80010daa023c0f781c71d4a3acca1281b4804b197401281c7000e000c107800d0026045c00086d51a6e396c4ad820713f900960038003041e0034009811700021b540128045123200fc72d895b02ee27f201fc00d0026045ca21803f048208947264045801a004c08b94431ca5009600980612bba1a02009c52f0a6a0194006804514c2004c546820514de578c39a4013808a004c3c487910fda001c001800d14c2000436a81050036015437184b915260ddc01290308027001c0018045001a298403280010daa041400d84b915261ae402b87e500aa0ddc83585c900262a5c2c3845280af001c25c86e30002000c36a90310b0e2d4a022c0450fde1e4c00680572a02323a02bc0450fde1e4c3f287f1001a54046d08104808b0194006804500d2325c6478c7900ae01b42458491020a049435d8205097a0bc42188ca30fe61fe4205858d0f161c7c16d82e523e60424080821d032e0d1a02bc007001a01940228069192e323c0358c79024a08144c0800100061b5436994df1ac60fcc1f6813500e201bc775823904823b6c76f815700ad01be00380030002049436a800d0a3251dc76c800d00de325a038c0070006000436a8ee31e5251dc11c8ef080db001c0068065008a01a464b8c8f18f20494102800100ea2c8c07b807100d901d6003800100061b543698ee7269625cc60f80531aa101c6003800d00ca01140348c97191e31e4092800300021b54a3781331e7601be2d68431020901b680c8f2528de04ca035c0070002000c36a800d095206340f0838907424482034c10b244616446614045820a006c006894f1936087c0228c790ff21c7c0814045801a253c6d0804480cb00346208a51021601949118c4480cb29440068175188101860068060809f1a4ca0a403d800e000c00086d51fc218ca00dc007001a03ac00380e1000100163f7879305b61f943ca82310205000e00d800d28860194003801b001a045c01e8e81009e03b408a8003000a047c2738e8925320fd2032c01b001a045c7108e0e807b001c000803d0036003408b804f01da0fc47458241047239dca38800e809f000c02784b7007a006c26687ef0f2613b400791f91d2d016e06588ef1cfe023c742404f801a298400380ed022a013c002800d1951013e0068c8f0006006c08b80050a823a2494c8e3b03762b62001c04f0036000c023c10b03a5000e003817b0006188c0f24003800e05ec006801b022e0004023826503ca0fe41f883f71d0a3a0473f8d3b0006016c72782051985016e00d800d022e00f4913925b001e08d473b40478036003408b820f04ce393a01ec0071c8a4bec01e80ed151900f6003803d001a006ca2181171c8a4bec10280951c9e4e9473f403d800e003497d803581da2982018c09508d10016006801b022e001c00280311c8a083c02d803d008e41f401a836100ca403201ac00700b60014005914b000e00140188e45041e483402d804720fa00340498c4b00ca17cc01a900903de401a018c00720fa01a402d803d000a002c00d800d0002045ca218e85202a452c01880931e6a08540664065801a08040324069800e223402dc007000a003400d92fb0932045ca218d01041e003c1188e4e807b) (q (ReplayFast.packedGroup 5 0x331c15d81f10011002e002801b0a5e045c02f80070016072402d8007000a006c297800b022e017c7078e8100a200342bb85831d123eb42738a4700220b7c15d400b95b60c5c0374005800a007c0054005806a0084032800500325752002c00500425752002c021003e009403b8079005201e403b806501b20374732800480533aa4183869d0051009600780652192087c0354021803e0084005807700f24bf2010c01f089d0016002801f80aa00a2005d5d528da2e8a002c065000a43d44dd80810016011487c80332116007c010802521d2192c31a8d1e803f0014247801e806708b4aea402580ca26ec23d80410ac5007e032800521ea007c00690391a7e009402e90f7020e0124030803308ca011a00fc0652072041c9f3400580ca001466380591a35001602e90f7000a019400f80672ba9007e032822d02d60acc0fb809a800b14e404190df13de00141588c92800b017487b8065000a019411690f900521a64324946d003e0814807400580660012041c375024d0176303805c80170204876400187120002003c00b000d0006000812280ff0e4c003407d8932001a03dc0010e8901e60008d4680ef000494b40759a02001a039c00119fd01c6000826a80df00044ff406dab36001a035c00116e101a600082aa80cf00044974065a322001a031c00116c101860008bb880bf13cc003405d8dba001a02bc6cf000d015635f800680a71af4003404f89e2001a026c00117a501260008bc6808f00045fa404580020b32021c00103ad00fe0008a30807b000451d403b800228d201cc621000d00d600082c88067188c003402f8db2001a014c6db000d00960008bec804300045ff401d80022fda00dc4ef000d00660008f7a802f171c9d2401580020b9a008c00117b500360038019001a004480680150c463d4a00ad0f3002208fc8064011805e001c008800d0032005483e849923222f74a37820f09e2017486e92bf26b2005c1ad80291e2a3a147db803b214a340407180c704f6003c02f93772111005600892bf000e003400a90f30c462c8c78a801b21de001c006862328de13c41f8805d26b24374742846b09ce01ca00dc007001a43cc311801921e24ee486e8a6f09ca018a00ac00100224afca36800f046e429494b80208023001c00680190022009413280150c46006c102900d238a084c0198049009a376408e80bf00f24a9402f401b80322a3200ac015005e006c879801120ca0c34116800f046e08cc85290bb2019006e879801d00320034350801b1786035a017c00725f6003200ac007001a4bec000802b045200441698f73005e006400d8309061a2d8412880148023) (ReplayFast.packedGroup 4 0xfa005c0190036002a00cccbd0032331a00dc005009e0e6a007c00f00270014000804f002600440268017802e00f401d801980ea049a00bc6bb096e0494781868d0fca1e5c03f82e5043e0072009c00b037e0014000804f0026014c03e8e190b2a244c64b4013800a00040278013198e443464f40138d72087c093918728e251b42dc8311259a4b62005c013152a002c093401380ea049c549400f8a820044006ccc70013087c18b8009001d0006003801709520034009800f00ea0ac4a38946d0b72008c0008070802f14d400140138026087c62f4013871203a2005c22d056251c4a368229004607d418380688007000c00584dd0009002e001800700863eb42988005009e12a4522800c80130ac4a38946d0045000e0018007800a017c00d852f022e002401b810f0016001c0098e4f040a29a4aa68a5a80272c8c00b80cd1cfe4e8c047800c800f001400d852f022e00240058e0f00be043c3038037000e00640928011062e33140188c7c8017001400d80128013002c002805f000e00241e58073004d0026002801b0a5e00246da800b00be00640ec90c3043e0eaa00cc005003614bc08b800707ea3c34031807a8013001400d852f022e002c73e800700c601ec71d805f00e60f2c7408e0f00a23eb400680c7148e15dc74484e70022))) (q (ReplayFast.packedGroup 2 0x3c4a000c0010006001c3e480048003000402a8039005d00060028001009e002c0048011009a3ddc01d8017024e087c37585b900d21ad2004c0070002002c004848f00250026002804f191e006c004910d1509002666380090031002e00380050002013c001800f191e002c00d800d0a8e041200dc011221a) (q (ReplayFast.packedGroup 1 0x4d40998003000a000460f80f500ae1a9403b8e6f1895000e000813301ea00b40158135016e02d4934806d257e00bc02a82270d0e0f3418481a300d6) (ReplayFast.packedGroup 0 0x150002307c09a8133016a00ac07a8003000a012c11340058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37269 : (runProg 6 (evenMask 217) (s37269,get4 s37269 0) p37269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h27 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37269 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z7520,(R u1 Z4 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4739 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1868 u68 68),Z5652,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2663,Z7036,Z2663,Z2663⟩⟩,⟨⟨Z288,(R Z3975 u76 76),(R Z7639 u44 44),Z288⟩,⟨Z1114,(R Z4884 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5762,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2873 u120 120),(R Z7130 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4244 u56 56) u120 120),Z7770,(R u26 Z443 26)⟩,⟨Z1485,Z5052,Z1485,Z1485⟩,⟨Z2295,(R (R Z5847 u56 56) u120 120),Z2295,Z2295⟩,⟨(R (R Z3259 u125 125) u128 128),Z7232,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z689,(R (R Z4580 u56 56) u120 120),Z689,Z689⟩,⟨Z1729,(R (R Z5539 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u110 Z2495 110),(R Z6922 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3525,Z7375,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R Z7557 u44 44),(R u65 Z26 65)⟩,⟨(R u27 Z935 27),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1919,Z5686,Z1919,Z1919⟩,⟨Z2700,Z7055,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z319 71),(R Z4019 u76 76),(R Z7690 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z4928 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R (R Z5783 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2962 121),Z7153,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u27 Z499 27),Z4431,Z7810,(R u27 Z499 27)⟩,⟨(R u27 Z1572 27),Z5266,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2347 u125 125),Z5871,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R Z7261 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1759,(R (R Z5563 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u121 Z2547 121),(R Z6942 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7417,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z7588 u28 28),(R u1 Z42 1)⟩,⟨(R u20 (R u4 Z989 4) 20),(R Z4841 u76 76),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R Z1949 u46 46),(R (R Z5714 u56 56) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2758,Z7076,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),Z4056,(R Z7733 u28 28),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),(R (R Z4988 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2100 57),(R Z5803 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3055 121),Z7173,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z599,Z4490,Z7835,Z599⟩,⟨Z1614,Z5286,Z1614,Z1614⟩,⟨Z2407,(R Z6559 u28 28),Z2407,Z2407⟩,⟨Z3388,Z7290,Z3388,Z3388⟩⟩,⟨⟨Z779,Z4648,Z779,Z779⟩,⟨Z1797,Z5602,Z1797,Z1797⟩,⟨Z2589,(R Z6978 u44 44),Z2589,Z2589⟩,⟨Z3645,Z7455,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z7615,Z194⟩,⟨Z1074,(R (R (R Z4865 u56 56) u76 76) u120 120),Z1074,Z1074⟩,⟨(R u7 Z1986 7),Z5745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z7098,Z2836,Z2836⟩⟩,⟨⟨Z387,Z4096,(R Z7751 u28 28),Z387⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5023 u107 107),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R u110 Z2180 110),Z5824,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7205 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z651,(R (R Z4543 u56 56) u120 120),Z651,Z651⟩,⟨(R u1 Z1678 1),Z5309,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2451,Z6898,Z2451,Z2451⟩,⟨Z3451,Z7335,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4699 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),Z5627,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z7002,Z2635,Z2635⟩,⟨Z3694,Z7490,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R Z7524 u28 28),(R u1 Z12 1)⟩,⟨Z897,(R Z4743 u76 76),Z897,Z897⟩,⟨Z1874,Z5668,Z1874,Z1874⟩,⟨Z2668,Z7040,Z2668,Z2668⟩⟩,⟨⟨Z293,(R Z3996 u76 76),(R Z7647 u28 28),Z293⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4889 u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2031,Z5766,Z2031,Z2031⟩,⟨Z2877,(R Z7134 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u26 Z454 26),Z4383,Z7785,(R u26 Z454 26)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5236,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),Z5852,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3317,(R Z7244 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R Z699 u94 94),(R Z4590 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1738,Z5545,Z1738,Z1738⟩,⟨(R u57 Z2509 57),Z6927,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z7385,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R Z7562 u44 44),(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4823 u56 56) u76 76) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1923,Z5693,Z1923,Z1923⟩,⟨(R (R Z2715 u84 84) u120 120),Z7061,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4024 u76 76),(R Z7694 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z4934 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u120 120),(R (R Z5787 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3019 57),(R Z7159 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u27 Z509 27),Z4450,Z7816,(R u27 Z509 27)⟩,⟨Z1583,Z5271,Z1583,Z1583⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6103,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3355,Z7270,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R Z4620 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5571,Z1763,Z1763⟩,⟨Z2556,Z6960,Z2556,Z2556⟩,⟨Z3613,Z7421,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R Z7592 u28 28),(R u65 Z67 65)⟩,⟨Z1032,(R Z4849 u76 76),Z1032,Z1032⟩,⟨Z1954,(R Z5724 u107 107),Z1954,Z1954⟩,⟨(R (R Z2767 u118 118) u125 125),Z7082,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4074,(R (R Z7737 u28 28) u44 44),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4999 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,(R Z5809 u107 107),Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7182,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4507,(R Z7843 u44 44),Z623⟩,⟨Z1637,Z5290,Z1637,Z1637⟩,⟨Z2415,Z6886,Z2415,Z2415⟩,⟨Z3415,Z7295,Z3415,Z3415⟩⟩,⟨⟨Z787,(R (R Z4662 u56 56) u120 120),Z787,Z787⟩,⟨(R Z1815 u107 107),Z5607,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6986,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3661,Z7468,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,Z7620,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z4870 u76 76) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u56 56),Z7104,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4110 u56 56) u120 120),(R (R Z7755 u28 28) u44 44),(R u1 Z405 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5028 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2210 u44 44),Z5831,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7211 u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z657,(R Z4555 u107 107),Z657,Z657⟩,⟨(R u65 Z1695 65),Z5510,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6903,Z2463,Z2463⟩,⟨Z3458,(R Z7343 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4712 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,Z5632,Z1846,Z1846⟩,⟨Z2644,Z7011,Z2644,Z2644⟩,⟨Z3710,Z7495,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3758,(R Z7528 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z913 u84 84),(R Z4747 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R Z5673 u107 107),Z1894,Z1894⟩,⟨(R u20 Z2675 20),Z7044,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z298,(R Z4008 u76 76),Z7654,Z298⟩,⟨(R u7 Z1135 7),(R Z4894 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2045,Z5772,Z2045,Z2045⟩,⟨(R u57 Z2942 57),Z7143,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z462,Z4391,Z7798,Z462⟩,⟨(R u27 Z1554 27),Z5252,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u110 Z2323 110),Z5859,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R Z4595 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1750,Z5550,Z1750,Z1750⟩,⟨(R u57 Z2522 57),Z6932,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,(R Z7401 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z7572,(R u65 Z34 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4831 u76 76),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1928,(R (R Z5702 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2722,Z7066,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z328 71),(R Z4032 u76 76),(R Z7714 u44 44),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z4971,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3029 57),(R Z7163 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4466,(R Z7823 u44 44),(R (R Z541 u76 76) u107 107)⟩,⟨Z1595,Z5275,Z1595,Z1595⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z6311 u28 28),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3375,(R Z7279 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),Z4630,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,(R (R Z5584 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2573,Z6966,Z2573,Z2573⟩,⟨Z3618,(R Z7445 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R Z7596 u28 28),(R u65 Z71 65)⟩,⟨Z1051,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1051,Z1051⟩,⟨(R u110 Z1961 110),Z5730,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u62 Z2777 62),Z7086,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4083,(R Z7741 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5013,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3106,Z7196,Z3106,Z3106⟩⟩,⟨⟨Z632,(R Z4519 u107 107),Z7848,Z632⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5295 u56 56) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2429,Z6890,Z2429,Z2429⟩,⟨Z3427,Z7301,Z3427,Z3427⟩⟩,⟨⟨Z804,Z4670,Z804,Z804⟩,⟨Z1819,Z5613,Z1819,Z1819⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6992 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3670,Z7476,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z7624,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z4875 u76 76) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z5754 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2862,(R Z7108 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z422 65),Z4119,(R Z7760 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5036,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2282,(R (R Z5835 u56 56) u120 120),Z2282,Z2282⟩,⟨(R Z3233 u64 64),Z7219,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4560,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5516,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u110 Z2481 110),Z6908,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3472,(R Z7356 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4723 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,Z5638,Z1852,Z1852⟩,⟨Z2648,Z7022,Z2648,Z2648⟩,⟨Z3716,Z7499,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7541,(R u65 Z22 65)⟩,⟨Z917,(R Z4773 u76 76),Z917,Z917⟩,⟨Z1905,Z5681,Z1905,Z1905⟩,⟨(R u20 Z2682 20),Z7048,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4014 u76 76) u107 107),Z7675,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z4900 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2054 u56 56),Z5778,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2955 121),(R Z7148 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4408,Z7803,(R (R Z490 u76 76) u90 90)⟩,⟨(R u27 Z1564 27),Z5261,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2332,(R (R Z5866 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3328,(R Z7254 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),(R Z4604 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,(R Z5557 u107 107),Z1754,Z1754⟩,⟨(R u121 Z2538 121),Z6937,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3820,Z7583,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨Z2741,Z7071,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z332 71),(R Z4042 u76 76),(R Z7723 u44 44),(R u71 Z332 71)⟩,⟨(R u20 Z1183 20),Z4978,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2089 57),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7168 u44 44),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4478 u107 107),(R Z7827 u44 44),(R u4 Z548 4)⟩,⟨Z1603,(R Z5281 u107 107),Z1603,Z1603⟩,⟨Z2401,(R Z6411 u28 28),Z2401,Z2401⟩,⟨Z3382,(R Z7283 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z770,(R (R Z4640 u56 56) u120 120),Z770,Z770⟩,⟨(R Z1790 u3 3),(R (R Z5595 u56 56) u120 120),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2582 u58 58),Z6973,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3635,(R (R Z7449 u28 28) u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3863,Z7609,(R u20 (R u4 Z157 4) 20)⟩,⟨Z1058,(R Z4860 u76 76),Z1058,Z1058⟩,⟨(R Z1973 u118 118),Z5739,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2790 62),Z7092,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4088 u107 107),(R Z7745 u28 28),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5018 u56 56) u120 120),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2171,Z5818,Z2171,Z2171⟩,⟨(R (R Z3119 u122 122) u128 128),Z7200,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z646,Z4527,Z646,Z646⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨Z2441,Z6894,Z2441,Z2441⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z808,(R (R Z4683 u56 56) u120 120),Z808,Z808⟩,⟨(R u4 Z1825 4),(R Z5619 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R Z6996 u28 28),Z2623,Z2623⟩,⟨Z3689,Z7481,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z268,Z3886,(R Z7628 u44 44),Z268⟩,⟨(R Z1102 u30 30),(R Z4879 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2866,(R Z7124 u44 44),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z430 65),Z4224,(R (R Z7765 u28 28) u44 44),(R u65 Z430 65)⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z5044 u56 56) u120 120),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5840 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3255,Z7224,Z3255,Z3255⟩⟩,⟨⟨(R u110 Z682 110),Z4570,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1717,Z5531,Z1717,Z1717⟩,⟨Z2487,Z6916,Z2487,Z2487⟩,⟨Z3519,(R Z7360 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4728 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1861,(R (R Z5647 u56 56) u120 120),Z1861,Z1861⟩,⟨Z2658,Z7026,Z2658,Z2658⟩,⟨Z3724,(R Z7512 u28 28),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7521,(R u1 Z5 1)⟩,⟨(R u20 Z877 20),(R Z4740 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1869 u68 68),(R (R Z5660 u56 56) u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2664,Z7037,Z2664,Z2664⟩⟩,⟨⟨Z289,(R Z3976 u76 76),(R Z7643 u28 28),Z289⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4885 u76 76),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),Z5763,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2874 u120 120),(R Z7131 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u26 Z450 26),Z4252,(R Z7772 u44 44),(R u26 Z450 26)⟩,⟨Z1487,(R (R Z5054 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2306,Z5848,Z2306,Z2306⟩,⟨(R (R Z3260 u125 125) u128 128),Z7235,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u110 Z691 110),Z4582,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1734,Z5540,Z1734,Z1734⟩,⟨Z2498,Z6923,Z2498,Z2498⟩,⟨Z3530,Z7377,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z7558,(R u65 Z27 65)⟩,⟨Z956,(R Z4813 u76 76),Z956,Z956⟩,⟨Z1920,(R (R Z5690 u56 56) u120 120),Z1920,Z1920⟩,⟨Z2706,Z7056,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z320 71),(R Z4020 u76 76),(R Z7691 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z4931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,Z5784,Z2069,Z2069⟩,⟨(R u121 Z2963 121),(R Z7154 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z500,(R Z4434 u107 107),(R Z7812 u44 44),Z500⟩,⟨Z1577,Z5267,Z1577,Z1577⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z5872 u56 56) u120 120),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),(R Z4614 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1760,Z5565,Z1760,Z1760⟩,⟨(R u121 Z2548 121),(R Z6949 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7418,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7589 u28 28),(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4843 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1950 u46 46),Z5715,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2761,Z7077,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),Z4067,(R Z7734 u28 28),(R u7 Z337 7)⟩,⟨Z1210,Z4990,Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7174,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z609,Z4494,(R Z7837 u44 44),Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5287,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2408,(R Z6563 u28 28),Z2408,Z2408⟩,⟨Z3390,Z7291,Z3390,Z3390⟩⟩,⟨⟨Z780,Z4651,Z780,Z780⟩,⟨Z1803,Z5603,Z1803,Z1803⟩,⟨Z2590,Z6979,Z2590,Z2590⟩,⟨Z3647,Z7456,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,Z7616,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R Z4867 u76 76),Z1075,Z1075⟩,⟨(R u7 Z1987 7),(R (R Z5747 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,Z7100,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z389 1),Z4100,(R Z7752 u28 28),(R u1 Z389 1)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R Z5024 u107 107),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R Z2186 u122 122),(R (R Z5825 u56 56) u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7207,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z652,(R (R Z4544 u56 56) u120 120),Z652,Z652⟩,⟨(R u65 Z1689 65),(R (R Z5310 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u107 107),Z6899,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3452,Z7336,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4700 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),Z5628,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2640,Z7003,Z2640,Z2640⟩,⟨Z3696,(R Z7491 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,(R Z7525 u28 28),(R u1 Z14 1)⟩,⟨Z909,(R Z4744 u76 76),Z909,Z909⟩,⟨Z1876,(R (R Z5669 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2669,Z7041,Z2669,Z2669⟩⟩,⟨⟨Z294,(R Z3998 u76 76),(R (R Z7648 u28 28) u44 44),Z294⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4890 u76 76),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2032,Z5767,Z2032,Z2032⟩,⟨(R u57 Z2938 57),(R Z7135 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u26 Z456 26),Z4384,(R Z7787 u44 44),(R u26 Z456 26)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5237,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2318 u46 46),(R (R Z5854 u56 56) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,Z7246,Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4591 u107 107),Z705,Z705⟩,⟨Z1741,Z5547,Z1741,Z1741⟩,⟨(R u57 Z2512 57),(R Z6928 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7386,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7564,(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4825 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1924,(R (R Z5695 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2717 u84 84) u120 120),Z7062,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4026 u76 76),(R Z7695 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z4935,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,Z5788,Z2078,Z2078⟩,⟨(R u57 Z3020 57),Z7160,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4458 u56 56) u120 120),Z7817,(R u27 Z512 27)⟩,⟨Z1588,Z5272,Z1588,Z1588⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6131 u28 28),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3359,Z7272,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),Z4623,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,(R (R Z5574 u56 56) u120 120),Z1764,Z1764⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩,⟨Z3614,Z7428,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R (R Z7593 u28 28) u44 44),(R u65 Z68 65)⟩,⟨Z1044,(R Z4851 u76 76),Z1044,Z1044⟩,⟨(R u110 Z1955 110),Z5726,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7083,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4076,(R Z7738 u28 28),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5009 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5810 u107 107),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7186,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4510,(R Z7844 u44 44),Z625⟩,⟨Z1638,Z5291,Z1638,Z1638⟩,⟨Z2423,Z6887,Z2423,Z2423⟩,⟨Z3422,(R Z7297 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z794,(R (R Z4663 u56 56) u120 120),Z794,Z794⟩,⟨(R Z1816 u107 107),(R Z5608 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6987,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3663,(R Z7470 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,Z7621,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z4871 u76 76) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2849 u56 56),Z7105,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4111 u56 56) u120 120),(R Z7757 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5029,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2212 u44 44),(R (R Z5832 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,Z7213,Z3211,Z3211⟩⟩,⟨⟨Z663,(R Z4556 u107 107),Z663,Z663⟩,⟨(R u65 Z1698 65),Z5511,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6905,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3469,Z7347,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z840 65),Z4719,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,Z5634,Z1847,Z1847⟩,⟨Z2645,Z7016,Z2645,Z2645⟩,⟨Z3712,Z7496,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7529 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1895,Z1895⟩,⟨(R u20 Z2676 20),Z7045,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4010 u76 76),Z7661,(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,Z5774,Z2048,Z2048⟩,⟨(R u57 Z2943 57),Z7145,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4392,(R Z7799 u44 44),(R (R Z487 u76 76) u90 90)⟩,⟨Z1555,(R (R Z5255 u56 56) u120 120),Z1555,Z1555⟩,⟨(R u110 Z2325 110),(R (R Z5860 u56 56) u120 120),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3325,(R Z7251 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),(R Z4596 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1751,(R Z5553 u107 107),Z1751,Z1751⟩,⟨(R u57 Z2524 57),Z6933,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,Z7405,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3808,(R Z7578 u28 28),Z35⟩,⟨(R u20 Z974 20),(R Z4832 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1930,Z5703,Z1930,Z1930⟩,⟨Z2731,Z7068,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4038 u56 56) u76 76) u120 120),Z7716,(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z4975,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),(R Z5795 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3030 57),Z7165,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4467,Z7824,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1600 u91 91),(R Z5277 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6359,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3376,Z7280,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),Z4635,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z5586,Z1773,Z1773⟩,⟨Z2576,Z6968,Z2576,Z2576⟩,⟨Z3619,(R Z7446 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,Z7599,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R Z4857 u76 76),Z1053,Z1053⟩,⟨Z1963,Z5734,Z1963,Z1963⟩,⟨(R u62 Z2780 62),Z7087,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4084,(R Z7742 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5015,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2163 110),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3107,Z7197,Z3107,Z3107⟩⟩,⟨⟨Z635,(R Z4520 u107 107),(R Z7849 u44 44),Z635⟩,⟨(R (R Z1655 u94 94) u128 128),Z5296,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2430,(R Z6891 u28 28),Z2430,Z2430⟩,⟨Z3430,Z7302,Z3430,Z3430⟩⟩,⟨⟨(R Z805 u76 76),Z4671,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1821,(R (R Z5614 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2613,(R Z6993 u28 28),Z2613,Z2613⟩,⟨Z3672,Z7477,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z3882,Z7625,Z247⟩,⟨Z1095,(R Z4876 u76 76),Z1095,Z1095⟩,⟨(R u71 Z2010 71),(R Z5755 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,Z7112,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z424 65),Z4215,(R Z7761 u28 28),(R u65 Z424 65)⟩,⟨Z1447,Z5038,Z1447,Z1447⟩,⟨Z2285,(R (R Z5836 u56 56) u120 120),Z2285,Z2285⟩,⟨(R Z3234 u64 64),Z7221,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4562,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u110 Z2482 110),Z6909,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3475,(R Z7357 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4724 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,Z5639,Z1855,Z1855⟩,⟨Z2649,(R Z7023 u44 44),Z2649,Z2649⟩,⟨Z3718,Z7500,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R Z7542 u44 44),(R u65 Z23 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z4774 u76 76),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1909,Z5683,Z1909,Z1909⟩,⟨(R u20 Z2686 20),(R Z7049 u44 44),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4015 u76 76) u107 107),Z7676,(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),(R (R Z5780 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2956 121),Z7149,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4411 u56 56) u120 120),Z7806,(R Z491 u90 90)⟩,⟨(R u27 Z1565 27),Z5262,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2334,(R (R Z5867 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3333,(R Z7255 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R Z4608 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z5558 u107 107),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6939,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7413 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3821,(R Z7584 u44 44),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z4837 u76 76),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1940,(R Z5708 u107 107),Z1940,Z1940⟩,⟨Z2744,(R Z7072 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z333 71),(R Z4046 u76 76),Z7725,(R u71 Z333 71)⟩,⟨Z1184,Z4981,Z1184,Z1184⟩,⟨(R u57 Z2091 57),(R Z5800 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7170,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4480 u107 107),(R Z7828 u44 44),(R u4 Z551 4)⟩,⟨(R Z1604 u91 91),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2402,Z6427,Z2402,Z2402⟩,⟨Z3384,Z7285,Z3384,Z3384⟩⟩,⟨⟨Z771,Z4643,Z771,Z771⟩,⟨(R Z1791 u3 3),Z5597,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2584 u58 58),Z6975,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3641,(R Z7450 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3864,Z7612,(R u20 (R u4 Z158 4) 20)⟩,⟨Z1067,(R Z4862 u76 76),Z1067,Z1067⟩,⟨Z1977,(R (R Z5740 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u62 Z2792 62),Z7093,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4091,(R Z7748 u28 28),(R u71 Z369 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5020,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u110 Z2173 110),Z5819,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7202,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z647,Z4528,Z647,Z647⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u107 107),Z6895,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3445,Z7326,Z3445,Z3445⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4684 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u4 Z1828 4),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2629,(R (R Z6997 u28 28) u44 44),Z2629,Z2629⟩,⟨Z3690,(R Z7483 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z269,(R Z3895 u76 76),Z7630,Z269⟩,⟨Z1103,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5759 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2868,Z7126,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R Z7766 u28 28),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),Z5046,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5842,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3256,Z7225,Z3256,Z3256⟩⟩,⟨⟨Z683,Z4575,Z683,Z683⟩,⟨Z1723,Z5532,Z1723,Z1723⟩,⟨Z2489,Z6918,Z2489,Z2489⟩,⟨Z3521,Z7364,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),Z4730,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1865,Z5649,Z1865,Z1865⟩,⟨Z2660,(R Z7027 u44 44),Z2660,Z2660⟩,⟨Z3733,Z7515,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R Z7522 u28 28),(R u1 Z6 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4741 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1870 u68 68),Z5664,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2665,Z7038,Z2665,Z2665⟩⟩,⟨⟨Z290,(R Z3984 u76 76),(R Z7644 u28 28),Z290⟩,⟨(R Z1125 u118 118),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2024,Z5764,Z2024,Z2024⟩,⟨(R Z2875 u120 120),(R Z7132 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u26 Z452 26),Z4379,(R Z7778 u44 44),(R u26 Z452 26)⟩,⟨Z1490,(R (R Z5055 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2310,(R (R Z5850 u56 56) u120 120),Z2310,Z2310⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7238 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u110 Z693 110),Z4586,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1735,Z5541,Z1735,Z1735⟩,⟨(R Z2505 u128 128),Z6925,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3531,Z7383,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z7559,(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4820 u76 76),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1921,Z5691,Z1921,Z1921⟩,⟨(R Z2713 u120 120),(R Z7058 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4022 u76 76),(R Z7692 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z4932,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5785,Z2071,Z2071⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7156,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u27 Z503 27),(R Z4435 u107 107),(R Z7813 u44 44),(R u27 Z503 27)⟩,⟨Z1581,(R Z5268 u107 107),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6031,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),(R Z4618 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,Z5568,Z1761,Z1761⟩,⟨(R u121 Z2550 121),Z6953,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,(R Z7419 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R Z7590 u28 28),(R u1 Z44 1)⟩,⟨Z1023,(R (R (R Z4846 u56 56) u76 76) u120 120),Z1023,Z1023⟩,⟨Z1951,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1951,Z1951⟩,⟨Z2764,(R Z7078 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),Z4068,(R Z7735 u28 28),(R u7 Z338 7)⟩,⟨Z1222,Z4991,Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z5806 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7175,Z3071,Z3071⟩⟩,⟨⟨Z620,(R (R Z4502 u56 56) u120 120),Z7841,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5288,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2411,Z6884,Z2411,Z2411⟩,⟨Z3412,Z7293,Z3412,Z3412⟩⟩,⟨⟨Z782,Z4654,Z782,Z782⟩,⟨(R Z1813 u107 107),Z5604,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2596,Z6981,Z2596,Z2596⟩,⟨Z3651,Z7459,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,Z7618,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z4868 u76 76) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5748,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2840,Z7101,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z392 1),Z4107,(R Z7753 u28 28),(R u1 Z392 1)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5025 u107 107),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2204,Z5827,Z2204,Z2204⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7209,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z653,Z4551,Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z5311 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2453 u107 107),Z6900,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3454,Z7337,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z821 1),Z4706,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1839 u44 44),(R (R Z5629 u56 56) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2642,Z7006,Z2642,Z2642⟩,⟨Z3707,Z7492,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7526 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4745 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,Z5670,Z1879,Z1879⟩,⟨(R u20 Z2670 20),Z7042,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z295,(R Z4002 u76 76),(R Z7649 u28 28),Z295⟩,⟨Z1129,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1129,Z1129⟩,⟨Z2035,Z5770,Z2035,Z2035⟩,⟨(R u57 Z2939 57),Z7139,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4387 u107 107),Z7789,(R u26 Z459 26)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5243,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2319 u46 46),Z5856,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,(R Z7248 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4592 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z5548 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u57 Z2516 57),Z6929,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,Z7390,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7566,(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z4828 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1925,Z5696,Z1925,Z1925⟩,⟨(R (R Z2718 u84 84) u120 120),Z7063,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4027 u76 76),(R Z7708 u44 44),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z4966,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),(R Z5790 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3021 57),Z7161,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4459 u56 56) u120 120),Z7820,(R Z515 u3 3)⟩,⟨Z1589,Z5273,Z1589,Z1589⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6211,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3372,Z7276,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4624,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R (R Z5578 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2563,Z6964,Z2563,Z2563⟩,⟨Z3615,Z7442,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7594 u28 28),(R u65 Z69 65)⟩,⟨Z1046,(R Z4853 u76 76),Z1046,Z1046⟩,⟨Z1957,Z5728,Z1957,Z1957⟩,⟨(R (R Z2770 u118 118) u125 125),Z7084,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4079,(R Z7739 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5010,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z5811 u56 56) u107 107) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7189,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z628,Z4515,Z7846,Z628⟩,⟨Z1640,Z5292,Z1640,Z1640⟩,⟨Z2425,Z6888,Z2425,Z2425⟩,⟨Z3424,Z7298,Z3424,Z3424⟩⟩,⟨⟨Z798,(R (R Z4664 u56 56) u120 120),Z798,Z798⟩,⟨(R Z1817 u107 107),Z5609,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2610 u122 122),(R Z6988 u44 44),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3665,Z7472,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,Z7622,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R (R Z4872 u76 76) u107 107),Z1083,Z1083⟩,⟨(R u7 Z1996 7),Z5752,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u56 56),Z7106,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4112 u56 56) u120 120),(R Z7758 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5033 u56 56) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2279,Z5833,Z2279,Z2279⟩,⟨Z3231,Z7216,Z3231,Z3231⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4558,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5512 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6906,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3470,(R Z7353 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z843 65),Z4720,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R (R Z5635 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2646,Z7019,Z2646,Z2646⟩,⟨Z3713,(R Z7497 u44 44),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7533,(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z4750 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R Z5679 u107 107),Z1897,Z1897⟩,⟨Z2680,Z7046,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z305 7),(R Z4011 u76 76),Z7673,(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z4897 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z5775,Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z7146,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4399,Z7800,(R Z488 u76 76)⟩,⟨Z1557,Z5256,Z1557,Z1557⟩,⟨(R u110 Z2326 110),(R (R Z5861 u56 56) u120 120),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R Z4600 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,(R Z5555 u107 107),Z1752,Z1752⟩,⟨(R u57 Z2525 57),Z6934,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3572,(R Z7407 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3810,Z7581,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z4833 u76 76),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1931,(R (R Z5705 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2735,Z7069,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7719 u44 44),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z4976 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5796 u107 107),Z2083,Z2083⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7166,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4470,Z7825,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1601 u91 91),(R Z5279 u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z6387 u44 44),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3378,Z7281,Z3378,Z3378⟩⟩,⟨⟨Z754,Z4636,Z754,Z754⟩,⟨(R Z1787 u3 3),Z5588,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2579,Z6969,Z2579,Z2579⟩,⟨Z3620,(R Z7447 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,Z7606,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z4858 u76 76),Z1054,Z1054⟩,⟨(R u110 Z1965 110),(R (R Z5735 u56 56) u120 120),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u62 Z2781 62),Z7089,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4086 u107 107),(R Z7743 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5016,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2164,(R Z5816 u107 107),Z2164,Z2164⟩,⟨Z3117,(R Z7198 u44 44),Z3117,Z3117⟩⟩,⟨⟨Z641,Z4523,Z7852,Z641⟩,⟨(R (R Z1656 u94 94) u128 128),Z5299,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2435,Z6892,Z2435,Z2435⟩,⟨Z3433,(R Z7303 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R Z806 u76 76),Z4672,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u4 Z1822 4),Z5616,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2619,(R Z6994 u28 28),Z2619,Z2619⟩,⟨Z3675,Z7478,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z263,Z3883,Z7626,Z263⟩,⟨(R Z1097 u30 30),(R Z4877 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),(R Z5756 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2864,Z7116,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z427 65),Z4216,(R (R Z7763 u28 28) u44 44),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5039 u56 56) u120 120),Z1461,Z1461⟩,⟨(R Z2289 u107 107),Z5837,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3235 u64 64),Z7222,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z679,Z4566,Z679,Z679⟩,⟨Z1706,Z5527,Z1706,Z1706⟩,⟨(R u110 Z2484 110),Z6911,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3512,(R (R Z7358 u28 28) u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4726 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,(R (R Z5640 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2651,Z7024,Z2651,Z2651⟩,⟨Z3719,Z7506,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R Z7548 u44 44),(R u65 Z24 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z4776 u76 76),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1911,(R (R Z5684 u56 56) u120 120),Z1911,Z1911⟩,⟨Z2694,Z7051,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4016 u76 76) u107 107),Z7687,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,Z5781,Z2057,Z2057⟩,⟨(R u121 Z2957 121),Z7150,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4412 u56 56) u120 120),(R Z7808 u44 44),(R (R Z492 u76 76) u90 90)⟩,⟨(R u27 Z1566 27),Z5264,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2336,(R (R Z5869 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3337,(R Z7256 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z5560,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z6940,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7414,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7586,(R u1 Z40 1)⟩,⟨(R u20 Z983 20),(R Z4839 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1945 u46 46),Z5710,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2745,Z7073,Z2745,Z2745⟩⟩,⟨⟨Z334,(R Z4047 u76 76),(R Z7727 u44 44),Z334⟩,⟨(R u20 Z1187 20),Z4985,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2093 57),(R Z5801 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3045 121),Z7171,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4482,Z7830,(R u4 Z557 4)⟩,⟨(R Z1605 u91 91),(R Z5283 u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2404,(R Z6551 u28 28),Z2404,Z2404⟩,⟨Z3385,(R Z7287 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z774,Z4646,Z774,Z774⟩,⟨Z1792,Z5598,Z1792,Z1792⟩,⟨(R Z2585 u58 58),Z6976,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3642,(R Z7451 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3866,Z7613,(R u20 (R u4 Z161 4) 20)⟩,⟨Z1070,(R Z4863 u76 76),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z5742,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2795 u56 56),Z7096,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4092,(R Z7749 u28 28),(R u71 Z370 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5021 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u110 Z2175 110),(R (R Z5820 u56 56) u120 120),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7203,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z649,Z4532,Z649,Z649⟩,⟨(R u1 Z1666 1),(R (R Z5307 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u107 107),Z6896,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,(R Z7328 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R Z810 u76 76),Z4691,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1830,(R Z5624 u107 107),Z1830,Z1830⟩,⟨Z2632,(R Z6998 u28 28),Z2632,Z2632⟩,⟨Z3691,(R Z7484 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z270,Z3927,Z7631,Z270⟩,⟨Z1105,(R Z4882 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5760 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2869,(R Z7128 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z436,Z4240,(R Z7767 u28 28),Z436⟩,⟨(R (R Z1472 u25 25) u30 30),(R (R Z5048 u56 56) u120 120),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5844 u56 56) u120 120),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3257,Z7227,Z3257,Z3257⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4578 u56 56) u120 120),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1724,(R Z5533 u107 107),Z1724,Z1724⟩,⟨(R u110 Z2491 110),Z6919,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3522,Z7371,Z3522,Z3522⟩⟩,⟨⟨Z864,(R Z4734 u76 76),Z864,Z864⟩,⟨(R Z1866 u68 68),(R (R Z5650 u56 56) u120 120),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2661,(R Z7031 u44 44),Z2661,Z2661⟩,⟨Z3735,Z7516,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R Z7523 u28 28),(R u1 Z7 1)⟩,⟨(R u26 Z882 26),(R (R Z4742 u76 76) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1871,Z5667,Z1871,Z1871⟩,⟨Z2666,Z7039,Z2666,Z2666⟩⟩,⟨⟨Z292,(R Z3994 u76 76),(R Z7646 u28 28),Z292⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4888 u76 76),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2030,(R (R Z5765 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z2876 u120 120),(R (R Z7133 u28 28) u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z453,Z4380,Z7782,Z453⟩,⟨(R (R Z1495 u94 94) u125 125),Z5231,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2313,(R (R Z5851 u56 56) u120 120),Z2313,Z2313⟩,⟨(R Z3263 u125 125),Z7243,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u110 Z696 110),Z4587,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1736,Z5543,Z1736,Z1736⟩,⟨Z2507,Z6926,Z2507,Z2507⟩,⟨Z3550,(R Z7384 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7561 u44 44),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4822 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,Z5692,Z1922,Z1922⟩,⟨(R (R Z2714 u84 84) u120 120),Z7059,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4023 u76 76),(R (R Z7693 u28 28) u44 44),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z4933,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,(R (R Z5786 u56 56) u120 120),Z2074,Z2074⟩,⟨Z3018,Z7158,Z3018,Z3018⟩⟩,⟨⟨Z506,Z4443,Z7815,Z506⟩,⟨Z1582,Z5269,Z1582,Z1582⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6059,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3353,(R Z7268 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),(R Z4619 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,(R (R Z5569 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u121 Z2551 121),(R Z6955 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,Z7420,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨Z1025,(R Z4848 u76 76),Z1025,Z1025⟩,⟨(R u110 Z1952 110),(R Z5723 u107 107),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7080,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4071,(R Z7736 u28 28),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1229 u84 84),Z4992,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2131 u107 107),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7178 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4504 u56 56) u120 120),Z7842,Z621⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5289 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2413,Z6885,Z2413,Z2413⟩,⟨Z3413,Z7294,Z3413,Z3413⟩⟩,⟨⟨Z783,Z4659,Z783,Z783⟩,⟨Z1814,(R (R Z5605 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2602,(R Z6982 u28 28),Z2602,Z2602⟩,⟨Z3653,(R Z7464 u44 44),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,(R Z7619 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z4869 u76 76) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5749,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2846 u56 56),(R Z7103 u44 44),(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4108,(R Z7754 u28 28),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2207,(R (R Z5829 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u62 Z3181 62),Z7210,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z654,(R Z4554 u107 107),Z654,Z654⟩,⟨(R u65 Z1694 65),Z5509,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6901,Z2454,Z2454⟩,⟨Z3456,Z7338,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4711 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z5631,Z1845,Z1845⟩,⟨Z2643,Z7010,Z2643,Z2643⟩,⟨Z3708,Z7494,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R (R Z7527 u28 28) u44 44),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4746 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5672 u107 107),Z1893,Z1893⟩,⟨Z2674,(R Z7043 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z296,(R Z4007 u76 76),(R Z7650 u28 28),Z296⟩,⟨(R u7 Z1132 7),(R Z4893 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R (R Z5771 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2940 57),(R Z7141 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4388 u107 107),(R Z7791 u44 44),(R u26 Z460 26)⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨(R Z2320 u46 46),(R (R Z5857 u56 56) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3321,(R Z7249 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4594 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5549,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6931,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7398,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R Z4830 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1927,(R (R Z5699 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2719,(R Z7064 u44 44),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),(R Z4030 u76 76),Z7709,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z4970 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),(R Z5791 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7162,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4462,Z7822,(R (R Z540 u76 76) u91 91)⟩,⟨Z1594,(R (R Z5274 u56 56) u120 120),Z1594,Z1594⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6271,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3373,Z7278,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),Z4627,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1766,Z5580,Z1766,Z1766⟩,⟨Z2570,Z6965,Z2570,Z2570⟩,⟨Z3616,(R Z7444 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R Z7595 u28 28),(R u65 Z70 65)⟩,⟨Z1049,(R Z4854 u76 76),Z1049,Z1049⟩,⟨(R u110 Z1959 110),(R (R Z5729 u56 56) u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2771 u125 125),(R Z7085 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4082,(R Z7740 u28 28),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5012 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5813 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3105,(R Z7192 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z631,Z4516,Z7847,Z631⟩,⟨Z1649,Z5294,Z1649,Z1649⟩,⟨Z2427,Z6889,Z2427,Z2427⟩,⟨Z3425,Z7300,Z3425,Z3425⟩⟩,⟨⟨Z800,Z4667,Z800,Z800⟩,⟨Z1818,Z5611,Z1818,Z1818⟩,⟨(R (R Z2611 u118 118) u122 122),Z6990,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3668,Z7474,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R Z7623 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1086,Z1086⟩,⟨(R u7 Z1997 7),(R Z5753 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,Z7107,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z421 65),Z4114,(R (R Z7759 u28 28) u44 44),(R u65 Z421 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5035,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2280,Z5834,Z2280,Z2280⟩,⟨(R Z3232 u64 64),(R Z7217 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4559,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5514,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6907 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3471,(R Z7354 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4722 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,Z5637,Z1850,Z1850⟩,⟨Z2647,Z7021,Z2647,Z2647⟩,⟨Z3715,Z7498,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7535 u44 44),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4771 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1903,Z5680,Z1903,Z1903⟩,⟨(R u20 Z2681 20),Z7047,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4012 u76 76),(R Z7674 u44 44),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),(R (R Z5776 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z7147,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4402,Z7801,(R (R Z489 u76 76) u90 90)⟩,⟨(R u27 Z1560 27),Z5258,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u110 Z2330 110),(R (R Z5863 u56 56) u120 120),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3327,(R (R Z7253 u28 28) u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),(R Z4602 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1753,Z1753⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7409,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3818,Z7582,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 Z977 20),(R Z4834 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1936,(R (R Z5706 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2740,Z7070,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4040 u56 56) u76 76) u120 120),Z7721,(R u71 Z331 71)⟩,⟨Z1182,Z4977,Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5797 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z7167 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,Z4474,Z7826,Z547⟩,⟨(R Z1602 u91 91),(R Z5280 u107 107),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u110 Z2396 110),Z6395,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3380,Z7282,Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R Z4639 u56 56) u120 120),Z758,Z758⟩,⟨(R Z1788 u3 3),Z5592,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2581 u58 58),(R Z6972 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3633,(R Z7448 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R Z7608 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R (R Z4859 u76 76) u107 107),Z1056,Z1056⟩,⟨(R u110 Z1968 110),Z5736,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u62 Z2789 62),(R Z7091 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4087 u107 107),(R (R Z7744 u28 28) u44 44),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5017,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u110 Z2167 110),Z5817,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7199,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z644,Z4524,Z644,Z644⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5300 u56 56) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2437,Z6893,Z2437,Z2437⟩,⟨Z3441,Z7314,Z3441,Z3441⟩⟩,⟨⟨(R Z807 u76 76),Z4679,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1824,(R Z5617 u107 107),Z1824,Z1824⟩,⟨Z2620,(R Z6995 u28 28),Z2620,Z2620⟩,⟨Z3677,(R Z7479 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z267,Z3885,(R Z7627 u44 44),Z267⟩,⟨(R Z1098 u30 30),(R Z4878 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5757 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2865,(R Z7118 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z428 65),(R Z4220 u107 107),(R (R Z7764 u28 28) u44 44),(R u65 Z428 65)⟩,⟨(R (R Z1469 u25 25) u30 30),Z5041,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5838,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3254,(R Z7223 u44 44),Z3254,Z3254⟩⟩,⟨⟨Z680,Z4567,Z680,Z680⟩,⟨Z1712,(R (R Z5529 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2485,Z6912,Z2485,Z2485⟩,⟨Z3517,(R Z7359 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4727 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,Z5646,Z1858,Z1858⟩,⟨Z2656,Z7025,Z2656,Z2656⟩,⟨Z3722,(R Z7508 u44 44),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,Z7552,(R u65 Z25 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z4780 u76 76),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1914,Z5685,Z1914,Z1914⟩,⟨Z2695,Z7054,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z318 71),(R Z4018 u76 76),(R Z7688 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z4927,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z5782,Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z7151,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4422,Z7809,Z493⟩,⟨(R u27 Z1571 27),(R (R Z5265 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2339,(R (R Z5870 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3339,Z7259,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z5562,Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z6941,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7416,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7587,(R u1 Z41 1)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z4840 u76 76) u107 107),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z1948 u46 46),Z5713,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2757,Z7075,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4048 u76 76),Z7732,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u20 Z1193 20),Z4987,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),(R Z5802 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z7172,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4486,Z7831,(R (R Z569 u28 28) u44 44)⟩,⟨Z1606,(R Z5284 u107 107),Z1606,Z1606⟩,⟨Z2405,(R (R Z6555 u28 28) u44 44),Z2405,Z2405⟩,⟨Z3386,(R Z7288 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z777,Z4647,Z777,Z777⟩,⟨Z1794,(R Z5599 u107 107),Z1794,Z1794⟩,⟨(R Z2586 u58 58),Z6977,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3644,(R Z7452 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3868,(R Z7614 u44 44),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1072,(R Z4864 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1984 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R Z7097 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z386 u68 68),Z4095,(R (R Z7750 u28 28) u44 44),(R Z386 u68 68)⟩,⟨(R u27 Z1358 27),(R Z5022 u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2177,Z5821,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7204,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z650,Z4540,Z650,Z650⟩,⟨(R u1 Z1672 1),Z5308,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u107 107),(R Z6897 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3449,(R Z7333 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z811,(R (R Z4698 u56 56) u120 120),Z811,Z811⟩,⟨(R u4 Z1831 4),Z5626,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,(R Z6999 u28 28),Z2634,Z2634⟩,⟨Z3692,Z7486,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z287,(R Z3974 u76 76),Z7632,Z287⟩,⟨Z1108,(R Z4883 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2872 u120 120),(R Z7129 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z440,(R (R Z4243 u56 56) u120 120),(R Z7768 u28 28),Z440⟩,⟨Z1484,(R (R Z5051 u56 56) u120 120),Z1484,Z1484⟩,⟨(R Z2294 u76 76),Z5846,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7228 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u110 Z687 110),(R (R Z4579 u56 56) u120 120),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1726,Z5534,Z1726,Z1726⟩,⟨(R u110 Z2493 110),Z6920,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3524,Z7372,Z3524,Z3524⟩⟩,⟨⟨(R u26 Z869 26),(R Z4738 u76 76),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1867 u68 68),(R (R Z5651 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2662,Z7035,Z2662,Z2662⟩,⟨Z3737,(R Z7518 u44 44),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37269 ok37269)
