import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s39010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 8117288054694580748428) (lf 8043483061248158040088) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926222913568) (lf 747680009770287126) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709622460577) (lf 828752501456273430) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 6644097059) (lf 7084387479601361141788) (lf 6644097059) (lf 6644097059)) (node (lf 14027382921) (lf 828753600028393480) (lf 14027382921) (lf 14027382921)) (node (lf 7449927727) (lf 8781587012478017601562) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 85770967351324) (lf 14027071633) (lf 14027071633)) (node (lf 11068532859376786243596) (lf 8265123224305089069100) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 828747003226963980) (lf 7449747535) (lf 7449747535)) (node (lf 136904835801273) (lf 118759605190694) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101715631349909) (lf 112155958018059) (lf 101715631349909) (lf 101715631349909)) (node (lf 170432221659158) (lf 9150620994035402981440) (lf 170432221659158) (lf 170432221659158)) (node (lf 122610379350171) (lf 7305586274501646270484) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 1044943977549987910) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 7527109335172172431384) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 5460866824533992112136) (lf 141300197630113) (lf 141300197630113)) (node (lf 1605796) (lf 882806692101259286) (lf 1605796) (lf 1605796))) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 319523) (lf 9150503880653881835548) (lf 319523) (lf 319523)) (node (lf 1044949476048404616) (lf 891813890416492552) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7449747505) (lf 8560081971703559094304) (lf 7449747505) (lf 7449747505))) (node (node (lf 7748434236364146507923) (lf 918828887084204043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 9371810782835944980538) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 828753600296828940) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 999917875672891430) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 126452897726548) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 9150566957436944203852) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832738461) (lf 6272631656766815633428) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 999917877283504190) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 53330676293657) (lf 918817892639277080) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 972858892499451912) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 1044953870872936470) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433745) (lf 123154362793995) (lf 1433745) (lf 1433745)) (node (lf 7046750217) (lf 9150593952646429409308) (lf 7046750217) (lf 7046750217)) (node (lf 14698504387) (lf 8560289124092278980616) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 8781695102167609573408) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 102263641767994) (lf 85771907383428) (lf 85771907383428)) (node (lf 16040452263) (lf 8265123232001670463546) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 8191147079233580695564) (lf 5839167571) (lf 5839167571)) (node (lf 1153061708313116862) (lf 999900284157935664) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073868947) (lf 139647037456470) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 1117015860944044116) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 8560081965106489327636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 8781695128555888640080) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 123705863938193) (lf 1143997876692238360) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687883331) (lf 6493974564656153624584) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016103) (lf 7453250302382673575962) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957261) (lf 83568655269899) (lf 5435957261) (lf 5435957261)) (node (lf 12550774955) (lf 9371810775139363586092) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301387) (lf 8191020978444014092300) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712130791) (lf 999917875538673700) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 105562176667712) (lf 18143619768341) (lf 18143619768341)) (node (lf 105564995961004) (lf 981890277923520576) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672278) (lf 972888579582279692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 999917876343980080) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 1117015862219309152) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117051) (lf 9150593986731289870426) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457250336) (lf 8560226080294565445652) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408183)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 8117414157133615890572) (lf 9371648634557661675544) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389105) (lf 792724802137096230) (lf 106115691389105) (lf 106115691389105)) (node (lf 8302034753247350751392) (lf 7674593214670058078230) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42334217707533) (lf 3539315) (lf 42334217707533) (lf 42334217707533)) (node (lf 11476983971) (lf 8264979100320919928860) (lf 11476983971) (lf 11476983971)) (node (lf 14564335813) (lf 972868788104249352) (lf 14564335813) (lf 14564335813)) (node (lf 16040911055) (lf 6493992592248802672672) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 981870489734168604) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 9150593961442522431532) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 7674539165976971395084) (lf 6375989319) (lf 6375989319)) (node (lf 1121531562716496056) (lf 972881984257245222) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 119309428007061) (lf 1035940073541779532) (lf 119309428007061) (lf 119309428007061)) (node (lf 16644571321) (lf 981896874993287244) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 6051225691885624573972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 999913478834339920) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 8264979098121896673304) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 6124949611188743929864) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616135) (lf 118759605059606) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6912532515) (lf 1035913683047972892) (lf 6912532515) (lf 6912532515)) (node (lf 1663051) (lf 999900281473581064) (lf 1663051) (lf 1663051)) (node (lf 1657385143260479568) (lf 936849888300892192) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1946361877) (lf 981879282806915083) (lf 1946361877) (lf 1946361877)) (node (lf 7449468971) (lf 9371864826031473524794) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 8560036924712169029644) (lf 6510223437) (lf 6510223437)) (node (lf 14093884496544365527102) (lf 8781650069469870669862) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85232590831888008332066826) (lf 136348770959444) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 9371981929517390020684) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 6494001592850987663380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 8560226107782356140102) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 87046201075363972919820304) (lf 9150503878454858579992) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 945866985711370435) (lf 6124994647185017716744) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407143297191) (lf 6125039693076896153626) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 702645106632753163) (lf 1695883) (lf 1695883)) (node (lf 7046832137) (lf 7084387488397454164012) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921869) (lf 5903624713299868942348) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 972868789983297572) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 981886979388424203) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622125) (lf 9150593969139103825978) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151123) (lf 909828289194442764) (lf 5839151123) (lf 5839151123)) (node (lf 17249067201) (lf 7453340386469849055280) (lf 17249067201) (lf 17249067201))) (node (node (lf 8043618171440365453450) (lf 1035947770123173978) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244527) (lf 1144050653250650196) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862815) (lf 936849887495585812) (lf 140202833862815) (lf 140202833862815)) (lf 3391789))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 123708011454617) (lf 9371927857734559154200) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736550504854511622) (lf 972865489569316872) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040681643) (lf 7010555466210603302938) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288604689) (lf 1008889885857349643) (lf 3288604689) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 9150503889449974857772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 6051207673089068548108) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716307161192) (lf 828759099599880230) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261025489527685140) (lf 1008911878707740736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105564995944592) (lf 1144019866924777536) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930329) (lf 8191291194421656813580) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178761) (lf 891817192172601406) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 1117019159478976523) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200551866527) (lf 9150621011627589025888) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025212113) (lf 8781695095570539806740) (lf 123710025212113) (lf 123710025212113)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 774702704428941336) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744817) (lf 1044926381270302758) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746396616225063072) (lf 6494019608349008805910) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351717) (lf 864776896133988380) (lf 1351717) (lf 1351717)) (node (lf 14564237449) (lf 828759097586614280) (lf 14564237449) (lf 14564237449)) (node (lf 140203773452495) (lf 7305658338692754096160) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 1116978477548142599) (lf 10403094675) (lf 10403094675)) (node (lf 846773498580123812) (lf 9372062976718496792620) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448519) (lf 8781343810401557757964) (lf 14027448519) (lf 14027448519)) (node (lf 1007675) (lf 7674737338654227218470) (lf 1007675) (lf 1007675))) (node (node (lf 119309428007049) (lf 1117004865827602443) (lf 119309428007049) (lf 119309428007049)) (node (lf 136352328261784) (lf 1144026463994544204) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253801626) (lf 6051252713483388846100) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 127557845844072) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 14966579351) (lf 864774696976515096) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 8559919828922833928200) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7305766419586253045782) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (node (lf 126455045701766) (lf 1035913683047989276) (lf 126455045701766) (lf 126455045701766)) (node (lf 12175256455500754599946) (lf 8560145008904202862600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657384043480219696) (lf 972881983854592032) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5704425477) (lf 1116987273641295883) (lf 5704425477) (lf 5704425477)) (node (lf 11879702699) (lf 1035930175722389562) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 7453250294686092181516) (lf 123709085573325) (lf 123709085573325)) (node (lf 141304358756543) (lf 118759605223466) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 102815008792731) (lf 119852807929867) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 126450683002964) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701903) (lf 8191102047635353419796) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522845) (lf 1071975471858434118) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 1008889885857841176) (lf 123705863954589) (lf 123705863954589)) (node (lf 1459208065340948484) (lf 7674521149379438624776) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1108013067185733798) (lf 7453223280784909303834) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1433759) (lf 837753097467133963) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 9371783753541599313964) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 6493920523659648335884) (lf 44535388872717) (lf 44535388872717)) (node (lf 991351) (lf 8560081973902582349860) (lf 991351) (lf 991351))) (node (node (lf 84023517438318590189256710) (lf 1116994971229945914) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362477613) (lf 9372062984415078187066) (lf 4362477613) (lf 4362477613)) (node (lf 186922681647172) (lf 7453340366678639755276) (lf 186922681647172) (lf 186922681647172)) (node (lf 1157564758855778496) (lf 7305793455477668479024) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143888236557) (lf 1117012563684425818) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523358271) (lf 1144034160575987798) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621479582) (lf 1071957876316946452) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3522861))) (node (node (node (lf 10268844169) (lf 3309935) (lf 10268844169) (lf 10268844169)) (node (lf 8265006124671624773784) (lf 9150620972045170425880) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503843527) (lf 6272631650169745866760) (lf 15503843527) (lf 15503843527)) (node (lf 1654954) (lf 936849887898239002) (lf 1654954) (lf 1654954))) (node (node (lf 9731940489) (lf 1116976278524854283) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 1008900880974118956) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 7010438364923710062604) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956300009) (lf 972874287675736102) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 119307280507029) (lf 1116998269764829248) (lf 119307280507029) (lf 119307280507029)) (node (lf 2523172) (lf 1116998268757917760) (lf 2523172) (lf 2523172)) (node (lf 52232909840411) (lf 1071975467966119948) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 1044939579503476798) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 1144050653854679160) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588751483038) (lf 675614719150833672) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179297) (lf 8191048005539336503318) (lf 123710025179297) (lf 123710025179297)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 8486276976612030644248) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 114361558327376) (lf 106115557105825) (lf 106115557105825)) (node (lf 15637979301) (lf 972874286601994262) (lf 15637979301) (lf 15637979301))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185315) (lf 9371810766343270563868) (lf 11611185315) (lf 11611185315)) (node (lf 15638077577) (lf 8191147077034557440008) (lf 15638077577) (lf 15638077577)) (node (lf 7449976913) (lf 828759099197227040) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013723795) (lf 1144000075715018763) (lf 12013723795) (lf 12013723795)) (node (lf 846773498580074636) (lf 8043645209526441345082) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 8781370831999322030092) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 8560199068592405823526) (lf 2105533) (lf 2105533))) (node (node (lf 7969822186296669536392) (lf 119855827861588) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1414197357364863002) (lf 1117004865827684428) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 14832853197) (lf 7305631310497920057364) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 1071984267011932264) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 35736342732825) (lf 8486367048604578218008) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 6124985639985762959368) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 8191246163922941165590) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2617548809) (lf 8486484144393913319452) (lf 2617548809) (lf 2617548809)) (node (lf 13758980291) (lf 8560181037701221892104) (lf 13758980291) (lf 13758980291)) (node (lf 1007715) (lf 8781587015776552484896) (lf 1007715) (lf 1007715))) (node (node (lf 702645114753925252) (lf 864793387331960843) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11745452199) (lf 1008908577555529786) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 828759097855049740) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773386943) (lf 855785096081817648) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073885339) (lf 126452897726550) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 1035947767908483156) (lf 12685107373) (lf 12685107373)) (node (lf 105784551419033653416149022) (lf 828755799856988180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 1044953874362597450) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 88521223381137) (lf 981868287690981400) (lf 88521223381137) (lf 88521223381137)) (node (lf 1679557) (lf 5903651732698609958920) (lf 1679557) (lf 1679557)) (node (lf 8121032807) (lf 8191102050933888303130) (lf 8121032807) (lf 8121032807))) (node (node (lf 1187857) (lf 918817891967762443) (lf 1187857) (lf 1187857)) (node (lf 10994520702000933650442) (lf 8043645201829859950636) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124497688531386380) (lf 7305577262904345001996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7986798679) (lf 936849888569327652) (lf 7986798679) (lf 7986798679))) (node (node (lf 83573018345606) (lf 918839886160166976) (lf 83573018345606) (lf 83573018345606)) (node (lf 532529) (lf 8486421113790339317824) (lf 532529) (lf 532529)) (node (lf 47834326425623) (lf 7453376395475658784780) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 8560181059691454447664) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 1035951066443415563) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8523341883) (lf 1117019159478976598) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 8560181044298291658772) (lf 1843297) (lf 1843297)) (lf 3473717))) (node (node (node (lf 221195) (lf 3441009) (lf 221195) (lf 221195)) (node (lf 1335331) (lf 7527046286976412385308) (lf 1335331) (lf 1335331)) (node (lf 15637995717) (lf 972867688592605192) (lf 15637995717) (lf 15637995717)) (node (lf 7315497005) (lf 7674755346455666966554) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715081) (lf 774704900767711243) (lf 10805715081) (lf 10805715081)) (node (lf 11068262641749675245580) (lf 981879282807259180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 6051225687487578062860) (lf 1695823) (lf 1695823)) (node (lf 136905775325369) (lf 882806693175001126) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 101715094462601) (lf 1144019867797536832) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228177943) (lf 9150566950839874437184) (lf 4228177943) (lf 4228177943)) (node (lf 12765696388194831515674) (lf 5903633724897170210836) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260685) (lf 118760410644548) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 7084252369413516525592) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 675621316220600340) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961617) (lf 8191075027137100775446) (lf 123709890961617) (lf 123709890961617)) (lf 3440961))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 8117414157133615939732) (lf 8264843990133075312664) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421881) (lf 792716006044074006) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441441) (lf 6494001593950499291158) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1400971) (lf 3424627) (lf 1400971) (lf 1400971)) (node (lf 11208532131) (lf 837755298235498524) (lf 11208532131) (lf 11208532131)) (node (lf 15638143175) (lf 7010510420318724866056) (lf 15638143175) (lf 15638143175)) (node (lf 8523735087) (lf 1044953871141371930) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 85767544340491) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 8486484153190006341676) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 7010456379322219577356) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315186392) (lf 999900283486847014) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 119307817394325) (lf 981896874993221643) (lf 119307817394325) (lf 119307817394325)) (node (lf 170432221462550) (lf 9371981922920320254016) (lf 170432221462550) (lf 170432221462550)) (node (lf 121510733439179) (lf 7674521155976508391444) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244303) (lf 1071965575314260038) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 10805829783) (lf 837753099212242968) (lf 10805829783) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 5682227753418909384712) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15570862244) (lf 891813891356016662) (lf 15570862244) (lf 15570862244))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 385063) (lf 85767679016988) (lf 385063) (lf 385063)) (node (lf 1044953874094915720) (lf 909828288926007304) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315726417) (lf 8781442900588476366880) (lf 7315726417) (lf 7315726417))) (node (node (lf 1220629) (lf 94567060373548) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 918836584202731578) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 7305658327697637818380) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902529118) (lf 1044953871946678310) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738740763) (lf 126450682986507) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 9371927886321861476428) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008927827197264028) (lf 6493992585651732906004) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3277083) (lf 1044953873557291070) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293649) (lf 8043699234030272217112) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 8191020976244990836744) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 8560289131788860375062) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695889) (lf 126452897726475) (lf 1695889) (lf 1695889)) (node (lf 3288637449) (lf 9150620974244193681436) (lf 3288637449) (lf 3288637449)) (node (lf 8043708269824413548682) (lf 8781695088973470040072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 6494001601647080685604) (lf 2023603) (lf 2023603))) (node (node (lf 85772108734596) (lf 102260219002891) (lf 85772108734596) (lf 85772108734596)) (node (lf 16040583343) (lf 9150566947541339553850) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 8560081960708442816524) (lf 6107603027) (lf 6107603027)) (node (lf 1148553160883421374) (lf 1044936280431722544) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6862900449933387776138) (lf 139646433148939) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864795044787617948) (lf 1144037459110920276) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140202833862875) (lf 855785094202769428) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195179) (lf 1044957173837004894) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 123708011454621) (lf 8265123213309972791320) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687948871) (lf 828750301493461000) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908967) (lf 7674611231267590848538) (lf 1908967) (lf 1908967))) (node (node (lf 2214731785) (lf 981868290710913048) (lf 2214731785) (lf 2214731785)) (node (lf 11745452195) (lf 918828887621337132) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 8559955859918876213260) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783975) (lf 8781695104366632828964) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 105558888153099) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318457409680) (lf 1008911876090396736) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104419007622332438) (lf 8191264172823892541452) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 1044953872617766960) (lf 3514795) (lf 3514795))) (node (node (lf 103914654638235) (lf 1144037459715145824) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200686117039) (lf 9371954915616207143002) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457250336) (lf 999917874464931860) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 1302559) (lf 6862963498122637312024) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 101166210834470) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397716005191840) (lf 972868789043773462) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 12013854883) (lf 9150422815860589019164) (lf 12013854883) (lf 12013854883)) (node (lf 15638077637) (lf 8191102041038283653128) (lf 15638077637) (lf 15638077637)) (node (lf 16040911023) (lf 828752502127362080) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 981870486713761803) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511141) (lf 9371954890327439704108) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 972862191302819852) (lf 7449731143) (lf 7449731143)) (node (lf 1153058409375531192) (lf 8191210143922015158310) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 101715631349897) (lf 1035940071326973963) (lf 101715631349897) (lf 101715631349897)) (node (lf 136352328261784) (lf 1008918473160163404) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410684874907) (lf 6493947549655459119124) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 1044949475108126800) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 12819095707) (lf 8486340027006813945880) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 6272523563778688778248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029942616103) (lf 999900282413105174) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6912598055) (lf 1116978477548601372) (lf 6912598055) (lf 6912598055)) (node (lf 99739700883462732043010058) (lf 1044936277747367944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657385143260479536) (lf 118759605141536) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46731190542357) (lf 1008900883591462956) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 102260353433658) (lf 4228243495) (lf 4228243495)) (node (lf 5436448785) (lf 8781397853597086302220) (lf 5436448785) (lf 5436448785)) (node (lf 141304358953199) (lf 8781695105466144456742) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 85232590957989897477251082) (lf 139647037456468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816351084699) (lf 9372062994310682837068) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001999) (lf 828753600833699860) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440925) (lf 8781587036667273412678) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 87046201075363972919787536) (lf 9371864807339775852568) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 6493929528659879837704) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996358) (lf 6272613645666841002010) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1302663) (lf 774702701744422923) (lf 1302663) (lf 1302663)) (node (lf 1333122667527847972) (lf 7527109346167288709164) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 59928551710789) (lf 6051198665889813790732) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523817079) (lf 8560036937906308562980) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838675991) (lf 1008908580172857402) (lf 5838675991) (lf 5838675991)) (node (lf 4362477615) (lf 9371954898024021098554) (lf 4362477615) (lf 4362477615)) (node (lf 14698569923) (lf 936849886958714892) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 972881984928333872) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539877081226) (lf 1035947767908483083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244511) (lf 1008926169741606998) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699612319) (lf 118759605043220) (lf 140202699612319) (lf 140202699612319)) (lf 3440941))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 123708011454609) (lf 8486511163792654336024) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 8191075019440519381000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1949898) (lf 7453277323980437848090) (lf 1949898) (lf 1949898))) (node (node (lf 5436088337) (lf 1035911486239457304) (lf 5436088337) (lf 5436088337)) (node (lf 1417261) (lf 9371864818334892130348) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 6272568601973985820684) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307161192) (lf 7010555472807673069606) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261025489527668744) (lf 1008911876090232843) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12550824099) (lf 981890277923536960) (lf 12550824099) (lf 12550824099)) (node (lf 16711884953) (lf 8781587004781436207116) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 936853188446388286) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 1117019160754192486) (lf 121506572230805) (lf 121506572230805)) (node (lf 864796144299262110) (lf 9371981940512506298464) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025212065) (lf 6125012669280108625942) (lf 123710025212065) (lf 123710025212065)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 774702704563159064) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744801) (lf 101166881923120) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 828759098526138390) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017453136398098442) (lf 3449251) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 303139) (lf 8043645193033766928412) (lf 303139) (lf 303139)) (node (lf 15637979273) (lf 7010555456314998652936) (lf 15637979273) (lf 15637979273)) (node (lf 140203773452463) (lf 7674593220167616217120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 1116978478555529244) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 7527136375461634375738) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 6051252709085342334988) (lf 14966989007) (lf 14966989007)) (node (lf 1007725) (lf 972886382303821862) (lf 1007725) (lf 1007725))) (node (node (lf 6789122479188201341064) (lf 1144026463994478603) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 981896874993303628) (lf 1531963) (lf 1531963)) (node (lf 990912328639266970) (lf 6125039689778361270292) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 130856380727406) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 14966841503) (lf 864774697110732824) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 5534689829625983565832) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 972881983183503382) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (node (lf 126455515504774) (lf 1116978477548617756) (lf 126455515504774) (lf 126455515504774)) (node (lf 120410416455883) (lf 7674737322161552801800) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007735) (lf 972886381901168672) (lf 1007735) (lf 1007735))) (node (node (lf 83418980732527781374738436) (lf 1116987274916986924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 1116994970223018042) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 8191120057635816423436) (lf 15101206735) (lf 15101206735)) (node (lf 140204310388959) (lf 1044936280029069354) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407194837147) (lf 123154362794070) (lf 120407194837147) (lf 120407194837147)) (node (lf 846779546229620890) (lf 136347495612500) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701855) (lf 8560036929110215540756) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 8560289158177139441734) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910169) (lf 1035911484024717336) (lf 106113677910169) (lf 106113677910169)) (node (lf 13758931139) (lf 972859992011096072) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266164902) (lf 7674584209669826576410) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695903) (lf 864774700399067160) (lf 1695903) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 7527136367765052981292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 828743704692031500) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523800679) (lf 8781442902787499622436) (lf 8523800679) (lf 8523800679))) (node (node (lf 87421443301523) (lf 1116994970222805003) (lf 87421443301523) (lf 87421443301523)) (node (lf 401453) (lf 918839882737614912) (lf 401453) (lf 401453)) (node (lf 186922681647124) (lf 7674701295563557027852) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162371) (lf 8781532981377116962864) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 1144034161180262490) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 1035951066443415638) (lf 69823350956079) (lf 69823350956079)) (node (lf 9371954918371161129118) (lf 972881983049285652) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375413))) (node (node (node (lf 684626317392527492) (lf 3342703) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8265006124671624773776) (lf 9371981900930087698456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035941177349128326) (lf 6493992579054663139336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973564586) (lf 7674701303260138422298) (lf 15973564586) (lf 15973564586))) (node (node (lf 10805715085) (lf 1116976279800709144) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 1035922479140995116) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769868) (lf 7453160222693544607756) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 141303956299993) (lf 8560081975002093977638) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88520954929289) (lf 1116998268757737483) (lf 88520954929289) (lf 88520954929289)) (node (lf 2523156) (lf 1144019866924793920) (lf 2523156) (lf 2523156)) (node (lf 12765696389844703002698) (lf 8560289126291302236172) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178765) (lf 1071961177267748926) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638229) (lf 1144050653250650123) (lf 103914654638229) (lf 103914654638229)) (node (lf 1144019871287591070) (lf 792708309462679560) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 141302345490641) (lf 6125039690877872898070) (lf 141302345490641) (lf 141302345490641)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 4228112407) (lf 9150359763266782461976) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 14497022075) (lf 106115288670369) (lf 106115288670369)) (node (lf 1900740) (lf 8560081966206000955414) (lf 1900740) (lf 1900740))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185285) (lf 918820091528314908) (lf 11611185285) (lf 11611185285)) (node (lf 15638143113) (lf 8560081958509419560968) (lf 15638143113) (lf 15638143113)) (node (lf 7449976881) (lf 7305703374689027883040) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161207443) (lf 837764092583575563) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 8265006138411358617658) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 828752500785184780) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 8191291208715307974694) (lf 1810621) (lf 1810621))) (node (node (lf 7969822190145161576584) (lf 119852807913483) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104751532957843482) (lf 1144026463994560588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853149) (lf 972865490374623252) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 972886383914434622) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 9150449835259330035736) (lf 53328528777241) (lf 53328528777241)) (node (lf 6644359235) (lf 6493920521460625080328) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 972891878788300822) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187979) (lf 83571943604235) (lf 1187979) (lf 1187979)) (node (lf 7046750245) (lf 9150566931048665137180) (lf 7046750245) (lf 7046750245)) (node (lf 14698520779) (lf 8560226073697495678984) (lf 14698520779) (lf 14698520779)) (node (lf 1007699) (lf 999917875270238240) (lf 1007699) (lf 1007699))) (node (node (lf 702645114753925252) (lf 864793392365174842) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226795) (lf 1035930175722405946) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 7453277316283856453644) (lf 15101206673) (lf 15101206673)) (node (lf 1153061708850118878) (lf 891813893100847152) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 102815008776339) (lf 126450683002891) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107357) (lf 1117012562409111636) (lf 12685107357) (lf 12685107357)) (node (lf 105785658228184424664121374) (lf 828759098391920660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326241) (lf 1044953874765250640) (lf 3326241) (lf 3326241)))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 106113677893785) (lf 1008889885857857560) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613957) (lf 828747002958528520) (lf 1613957) (lf 1613957)) (node (lf 860263) (lf 6494019610548032061466) (lf 860263) (lf 860263))) (node (node (lf 1140957193) (lf 83571944095768) (lf 1140957193) (lf 1140957193)) (node (lf 102816082665643) (lf 8265006130714777223212) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124496039062568972) (lf 7453151215494289850380) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974951) (lf 118759605174308) (lf 974951) (lf 974951))) (node (node (lf 86871620378758) (lf 918839882200645643) (lf 86871620378758) (lf 86871620378758)) (node (lf 106114751783085) (lf 9150503900445091135552) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 8191246158425383026700) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 8781541988576371720240) (lf 3326211) (lf 3326211))) (node (node (lf 1279038238836817932) (lf 1117015860944044039) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341855) (lf 1144040757645852758) (lf 8523341855) (lf 8523341855)) (node (lf 53332689952801) (lf 7674755343157132083220) (lf 53332689952801) (lf 53332689952801)) (lf 3506485))) (node (node (node (lf 352267) (lf 3457393) (lf 352267) (lf 352267)) (node (lf 2617548835) (lf 774704903452196892) (lf 2617548835) (lf 2617548835)) (node (lf 13356277897) (lf 8560027915313891016712) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 972891879056736282) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 837755296490422283) (lf 11879456905) (lf 11879456905)) (node (lf 11068532859376786292772) (lf 1035922479141011500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 6125012663782550487052) (lf 5436465227) (lf 5436465227)) (node (lf 141303956185305) (lf 891813892429758502) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119307280507017) (lf 112159246417996) (lf 119307280507017) (lf 119307280507017)) (node (lf 7986274327) (lf 8486511185782886891584) (lf 7986274327) (lf 7986274327)) (node (lf 104576584825607806998102042) (lf 6124994653782087483412) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 936857586492899398) (lf 3293453) (lf 3293453))) (node (node (lf 103914386137229) (lf 7526974227183351070744) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 747678910258659348) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961569) (lf 8560009908611962896406) (lf 123709890961569) (lf 123709890961569)) (lf 3473729))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 8117414157133615939724) (lf 8486204919017992585240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421873) (lf 765696607303057434) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345375905) (lf 828753600967917590) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1663115) (lf 3473779) (lf 1663115) (lf 1663115)) (node (lf 11476967587) (lf 837755298369716252) (lf 11476967587) (lf 11476967587)) (node (lf 14564253833) (lf 7305658325498614562824) (lf 14564253833) (lf 14564253833)) (node (lf 13503584176538181550126) (lf 8781650062872800903194) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7674638256168252833928) (lf 85770967367708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 9150566939844758159404) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 7305604284502109274124) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315186360) (lf 1044936279760633894) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715094446217) (lf 1008918475777507404) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 9372062987713613070400) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 972859992816402452) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 936859785516154954) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3539277) (lf 1335435) (lf 1335435)) (node (lf 12819112095) (lf 837753099346460696) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 5903588682303826657288) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 909828289865531414) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6912598055) (lf 981870486714220572) (lf 6912598055) (lf 6912598055)) (node (lf 1044953874766020744) (lf 936849886690279432) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7315529777) (lf 855785095008075808) (lf 7315529777) (lf 7315529777))) (node (node (lf 1946329107) (lf 94563637493771) (lf 1946329107) (lf 1946329107)) (node (lf 3154468903) (lf 8043699252721969889338) (lf 3154468903) (lf 3154468903)) (node (lf 5436465229) (lf 7453232280287582666764) (lf 5436465229) (lf 5436465229)) (node (lf 14093884496544902529086) (lf 1071975469710950438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707987) (lf 136348502523988) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 9150593979034708475980) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 828752501322055700) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8560289153779092930622) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 87045020344130017658339344) (lf 8265060162915189489688) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161600707) (lf 8559955857719852957704) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 8781695096670051434518) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 136348502523915) (lf 1302667) (lf 1302667)) (node (lf 7046832165) (lf 9371981903129110954012) (lf 7046832165) (lf 7046832165)) (node (lf 1679437) (lf 5534689831825006821388) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 102263641784378) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 9371927876426256826426) (lf 1450033) (lf 1450033)) (node (lf 5704933443) (lf 8781442889593360089100) (lf 5704933443) (lf 5704933443)) (node (lf 17249067257) (lf 1071957878195994672) (lf 17249067257) (lf 17249067257))) (node (node (lf 8043492070650799079562) (lf 1008926169741606919) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 1117019159478976596) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 891813891221798932) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 1071984269159415912) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 106113677861009) (lf 8486484142194890063896) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027664488512300269574) (lf 7010483398720960593928) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 972870988335497242) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 981868287690473483) (lf 3288473609) (lf 3288473609)) (node (lf 12550791339) (lf 8043699245025388494892) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 8781316788803793485836) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654621749478) (lf 828755801064947750) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 18143619768329) (lf 981890280943468608) (lf 18143619768329) (lf 18143619768329)) (node (lf 864788446912544912) (lf 1035933474257272896) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950553) (lf 8560199054298754662412) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 1071975470382039088) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682651) (lf 1144037459110920203) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200686117023) (lf 9150621008329054142554) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556703776) (lf 1044953870738718740) (lf 193520556703776) (lf 193520556703776)) (lf 3522871)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 2214846491) (lf 7084324427007554584600) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744825) (lf 118758396878886) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005126304) (lf 8191102048734865047574) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12013887651) (lf 9371783744745506291740) (lf 12013887651) (lf 12013887651)) (node (lf 14027366537) (lf 8560036922513145774088) (lf 14027366537) (lf 14027366537)) (node (lf 17114718415) (lf 6494001599448057430048) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 1008892084880637963) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8191048000041778364428) (lf 7449862223) (lf 7449862223)) (node (lf 1040507) (lf 8560145025396877279270) (lf 1040507) (lf 1040507))) (node (node (lf 119307817394313) (lf 1117004865827602439) (lf 119307817394313) (lf 119307817394313)) (node (lf 16644513944) (lf 1035940071327039564) (lf 16644513944) (lf 16644513944)) (node (lf 999920078253867210) (lf 828747003763834900) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195157) (lf 1071971072872398928) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3260753) (lf 1597603) (lf 1597603)) (node (lf 14966579355) (lf 9150422813661565763608) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 6493884492663606050824) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731273252903) (lf 1044936278686892054) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 3359103) (lf 253969) (lf 253969)) (node (lf 95668720124038) (lf 1144000075715477532) (lf 95668720124038) (lf 95668720124038)) (node (lf 12175202411205714526218) (lf 972881982243979272) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1657385143260282928) (lf 999900283084193824) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5704458261) (lf 1008900880973791243) (lf 5704458261) (lf 5704458261)) (node (lf 7449468967) (lf 981886979388637242) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 7010528436916257636364) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141304358887647) (lf 828759099868315690) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 85232590957989897410068490) (lf 139646433132555) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 119852807929940) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701911) (lf 7305658332095684329492) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473693) (lf 999917877820375110) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 83568655761432) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412128261) (lf 828744803935240200) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365787996326) (lf 828750302701420570) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1433735) (lf 837753097467133959) (lf 1433735) (lf 1433735)) (node (lf 1333122666856742920) (lf 837764094462738476) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 42336231399437) (lf 6124985642184786214924) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 828759099465662500) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659603) (lf 1035930177937129530) (lf 5838659603) (lf 5838659603)) (node (lf 401455) (lf 9150620990736868098106) (lf 401455) (lf 401455)) (node (lf 14698569875) (lf 1044936278015803404) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 8191210149419573297200) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1117012563415990362) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 1035947767908483158) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479630) (lf 999900282278887444) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3457325))) (node (node (node (lf 1677860873) (lf 3260783) (lf 1677860873) (lf 1677860873)) (node (lf 7084274890716363292816) (lf 9150593950447406153752) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13893165251) (lf 8560009900915381501960) (lf 13893165251) (lf 13893165251)) (node (lf 1949866) (lf 7674638252865355120666) (lf 1949866) (lf 1949866))) (node (node (lf 5436219409) (lf 1035911484024225803) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131685) (lf 94563772039212) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 6493929530858903093260) (lf 121510062301325) (lf 121510062301325)) (node (lf 25233924214) (lf 7305703377987562766374) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954929301) (lf 1035933476472012864) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 1008911876090413120) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007576) (lf 999917873928060940) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227913) (lf 118760007991358) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 1144040758250029158) (lf 103914386186381) (lf 103914386186381)) (node (lf 1144019871287689390) (lf 9372063005305799114848) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025179345) (lf 828747003898052630) (lf 123710025179345) (lf 123710025179345)) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 8043555118842196099096) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 118759067967536) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 7010555464011580047382) (lf 6913024035) (lf 6913024035))) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 368677) (lf 8486367050803601473564) (lf 368677) (lf 368677)) (node (lf 15638143185) (lf 7305703361494888349704) (lf 15638143185) (lf 15638143185)) (node (lf 1144045712428351662) (lf 8191102054232423186464) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161191059) (lf 1116978477548142603) (lf 14161191059) (lf 14161191059)) (node (lf 846773498580123788) (lf 864793388674187322) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 6493974566855176880140) (lf 16040730831) (lf 16040730831)) (node (lf 25502367852) (lf 8191246172719034187814) (lf 25502367852) (lf 25502367852))) (node (node (lf 7969714099905612644488) (lf 9060401236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576050203) (lf 1008918473160179788) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 6493974571253223391252) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 1044957171689521246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 1318945) (lf 8043645190834743672856) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 5903624711100845686792) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798886) (lf 8191210135125922136086) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (node (lf 1035923583015338118) (lf 1144000075715493916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 972886380290555912) (lf 13893214411) (lf 13893214411)) (node (lf 974947) (lf 972891879459389472) (lf 974947) (lf 974947))) (node (node (lf 86321931657363) (lf 1144008871808172043) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 1144016568389894202) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 8560054939110678544396) (lf 15101206733) (lf 15101206733)) (node (lf 140204310388927) (lf 7453340383171314171946) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102814874558611) (lf 123151745466379) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 139646433149012) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 8781397857995132813332) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211553) (lf 8781650087062056714310) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954585) (lf 1116976278525345816) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 8191029983444245594120) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 828753601236353050) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695919) (lf 864774695634010123) (lf 1695919) (lf 1695919)) (node (lf 10994466657705893576714) (lf 864785692092792876) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551661581) (lf 7010429357724455305228) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523800663) (lf 855785095276511268) (lf 8523800663) (lf 8523800663))) (node (node (lf 711652314142883974) (lf 1144016568389681163) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416605713) (lf 918839882871832640) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531270608053633044) (lf 8191210129628363997196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 7674737344151785357360) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 1144034160575987723) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956063) (lf 1117015860944044118) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621381278) (lf 8191237155624174780436) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3391797))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 8265006124671624741008) (lf 9372062965723380514840) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14027382981) (lf 828752500516749320) (lf 14027382981) (lf 14027382981)) (node (lf 893005) (lf 8191210137324945391642) (lf 893005) (lf 893005))) (node (node (lf 11879456909) (lf 1143997877296545816) (lf 11879456909) (lf 11879456909)) (node (lf 59926672416781) (lf 1116987273641623596) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 8191029985643268849676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905775456473) (lf 8781442903887011250214) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 101715631349911) (lf 1144019867529101376) (lf 101715631349911) (lf 101715631349911)) (node (lf 20669825044) (lf 8265123235300205346880) (lf 20669825044) (lf 20669825044)) (node (lf 12765696389844703002650) (lf 8781650055176219508748) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195149) (lf 909834889216999492) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 6346382606463792283672) (lf 121506840682645) (lf 121506840682645)) (node (lf 1144019321196232862) (lf 101164197568520) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025113761) (lf 828750302432985110) (lf 123710025113761) (lf 123710025113761)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 9371720692151699734552) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 122058139721822) (lf 141300197695665) (lf 141300197695665)) (node (lf 1900708) (lf 8781442895090918227990) (lf 1900708) (lf 1900708))) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 94569074278532) (lf 918820091662532636) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874766020804) (lf 8781442887394336833544) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7449944145) (lf 7674638256163890004000) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013756563) (lf 864785695515344940) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 8486367067296275890234) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 6272640659568023879692) (lf 14966972615) (lf 14966972615)) (node (lf 17181671612) (lf 8560226090190170095654) (lf 17181671612) (lf 17181671612))) (node (node (lf 7969822190145161560200) (lf 123154362794068) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1414197357163397146) (lf 8265123241897275113548) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 15101305037) (lf 8560009907512451268628) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 8560199081786545356862) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777233) (lf 9371810764144247308312) (lf 53328528777233) (lf 53328528777233)) (node (lf 13356277955) (lf 828743704423596040) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 8560226081394077073430) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187975) (lf 105562176487435) (lf 1187975) (lf 1187975)) (node (lf 3288653833) (lf 9371927859933582409756) (lf 3288653833) (lf 3288653833)) (node (lf 13893198019) (lf 999917873659625480) (lf 13893198019) (lf 13893198019)) (node (lf 811091) (lf 1044953871544025120) (lf 811091) (lf 811091))) (node (node (lf 85772108734610) (lf 918836583665713163) (lf 85772108734610) (lf 85772108734610)) (node (lf 16040452267) (lf 1116994970223034426) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 7674638245168773726220) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153061708850118846) (lf 936849889374634032) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 120407194820755) (lf 136348502523990) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559213) (lf 1144034160575987796) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 7010555462912068419604) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424553) (lf 1071975472529522768) (lf 3424553) (lf 3424553)))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 123705863938201) (lf 1035911484024733720) (lf 123705863938201) (lf 123705863938201)) (node (lf 13758931077) (lf 6051252706886319079432) (lf 13758931077) (lf 13758931077)) (node (lf 8121032807) (lf 828755800259641370) (lf 8121032807) (lf 8121032807))) (node (node (lf 2214731789) (lf 83568521052171) (lf 2214731789) (lf 2214731789)) (node (lf 11745468587) (lf 8486367059599694495788) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531337228) (lf 7674512144379207122956) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974935) (lf 1044936279626416164) (lf 974935) (lf 974935))) (node (node (lf 86871553228934) (lf 105562176651328) (lf 86871553228934) (lf 86871553228934)) (node (lf 106114751766673) (lf 9371864829330008408128) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 8560181039900245147660) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 972891880533131312) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305586188) (lf 1117015861950873696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405487) (lf 1144050653250650198) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556818512) (lf 8560199058696801173524) (lf 193520556818512) (lf 193520556818512)) (lf 3522869))) (node (node (node (lf 614411) (lf 3482023) (lf 614411) (lf 614411)) (node (lf 2885984291) (lf 8043555121041219354652) (lf 2885984291) (lf 2885984291)) (node (lf 14564335815) (lf 8781388844198808289288) (lf 14564335815) (lf 14564335815)) (node (lf 8523735143) (lf 8191291202118238208026) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940553) (lf 864776894657298443) (lf 14026940553) (lf 14026940553)) (node (lf 11068532859376786292748) (lf 1116987273641639980) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465223) (lf 6272586616372495335436) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185273) (lf 909828290939273254) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119309428007063) (lf 112155823800331) (lf 119309428007063) (lf 119309428007063)) (node (lf 170428463366166) (lf 9150593972437638709312) (lf 170428463366166) (lf 170428463366166)) (node (lf 122610379350227) (lf 6493929535256949604372) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326221) (lf 118760544862278) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 702645110390882328) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028256) (lf 101165002874900) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890896033) (lf 6272631657866327261206) (lf 123709890896033) (lf 123709890896033)) (lf 3506497))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 548869) (lf 548869)) (node (lf 8117414155484147122316) (lf 9150287705672744402968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421857) (lf 909811795379175450) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005191888) (lf 7305658333195195957270) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 12013838499) (lf 8043618171436002656284) (lf 12013838499) (lf 12013838499)) (node (lf 15637995657) (lf 7674593206973476683784) (lf 15637995657) (lf 15637995657)) (node (lf 17114718439) (lf 6125057710773940551712) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 85767678558219) (lf 1204243) (lf 1204243)) (node (lf 103915460059301) (lf 9371927868729675431980) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 7453178237092054122508) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315055288) (lf 1071957877524906022) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119307280490633) (lf 1008918473160097803) (lf 119307280490633) (lf 119307280490633)) (node (lf 12886417560) (lf 112155958083660) (lf 12886417560) (lf 12886417560)) (node (lf 122610245066907) (lf 8559964871516177481748) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 118761215950928) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 14966595743) (lf 8043618169236979400728) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 6051162634893771505672) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273482311) (lf 936849887629803542) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 843815) (lf 1008892084881096732) (lf 843815) (lf 843815)) (node (lf 1044953874766004360) (lf 118759604944904) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7047094321) (lf 891813892027105312) (lf 7047094321) (lf 7047094321))) (node (node (lf 5704425491) (lf 94563771711499) (lf 5704425491) (lf 5704425491)) (node (lf 4228243499) (lf 9150503897146556252218) (lf 4228243499) (lf 4228243499)) (node (lf 6510223439) (lf 8191102043237306908684) (lf 6510223439) (lf 6510223439)) (node (lf 14093884496544902398014) (lf 8560289140584953397286) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85231410240267290920763402) (lf 136347495596043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 9150621000632472748108) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 8560027921910960783380) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 972891881875308612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 87046200935750735069642768) (lf 8486421091800106762264) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 6051207670890045292552) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 6051252716781923729434) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 702645113813434392) (lf 1433739) (lf 1433739)) (node (lf 7046733833) (lf 9372062967922403770396) (lf 7046733833) (lf 7046733833)) (node (lf 44535388921925) (lf 5682263784414951669772) (lf 44535388921925) (lf 44535388921925)) (node (lf 16510501042) (lf 7674593222366639472676) (lf 16510501042) (lf 16510501042))) (node (node (lf 2080579607) (lf 102260353220619) (lf 2080579607) (lf 2080579607)) (node (lf 3288719405) (lf 8486511182484352008250) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 882806691430170636) (lf 6107619411) (lf 6107619411)) (node (lf 17249067233) (lf 7305766433879904206896) (lf 17249067233) (lf 17249067233))) (node (node (lf 8043618172539944263818) (lf 1008926169741606923) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592315) (lf 1144040757645852756) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862863) (lf 909828289731313684) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 8781695136252470034526) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1368199) (lf 3195235) (lf 1368199) (lf 1368199)) (node (lf 123705863905425) (lf 9150566928849641881624) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736546106338197510) (lf 7305631303900850290696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040041) (lf 8191120065332397817882) (lf 2040041) (lf 2040041))) (node (node (lf 5435957257) (lf 1008889888475185176) (lf 5435957257) (lf 5435957257)) (node (lf 12550758563) (lf 8265060173910305767468) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 5682272791614206427148) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 972870989140803622) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 981890277923356683) (lf 18143619751945) (lf 18143619751945)) (node (lf 105564995960976) (lf 1116998268757901376) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101272217) (lf 8781559983183671934988) (lf 15101272217) (lf 15101272217)) (node (lf 3383707) (lf 8781695110963702595632) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 1117019160485757030) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866543) (lf 9372063002007264231514) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212121) (lf 8560289130689348747284) (lf 123710025212121) (lf 123710025212121)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 7527046284777389129752) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 999890384996515878) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397715736690848) (lf 8560036930209727168534) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 801734203301724323) (lf 864776895999770652) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 15638143173) (lf 6494019600652427411464) (lf 15638143173) (lf 15638143173)) (node (lf 17114718383) (lf 828753601639006240) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 1035913683047514123) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 9371981911925203976236) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 8559982881516640485388) (lf 14027448523) (lf 14027448523)) (node (lf 1007707) (lf 8560172046994641551398) (lf 1007707) (lf 1007707))) (node (node (lf 119309428072601) (lf 1117004866834595916) (lf 119309428072601) (lf 119309428072601)) (node (lf 136352328261784) (lf 1117004865827668044) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253867162) (lf 8559982885914686996500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 122060287705182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095703) (lf 9371783742546483036184) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 7453115184498247565320) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 1071957876451164182) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (node (lf 1035923583015338118) (lf 981870486714236956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500821782538) (lf 8191210127429340741640) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1657385142991847472) (lf 1044936279357980704) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5704491029) (lf 1035922479140667403) (lf 5704491029) (lf 5704491029)) (node (lf 7449600047) (lf 1008908577555513402) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 7305676342096147333132) (lf 14027448525) (lf 14027448525)) (node (lf 141304358887615) (lf 936849888971980842) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87421711769747) (lf 119855827861590) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221082) (lf 123151745466452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 972868788909555732) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490077) (lf 1044953874094161990) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 106113677910173) (lf 981868287690965016) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953868503918561476612) (lf 7305586267904576503816) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071984270166769830) (lf 7453205266386399789082) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1695879) (lf 837753102634795032) (lf 1695879) (lf 1695879)) (node (lf 1333122667527847944) (lf 9150422824656682041388) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 59928820162629) (lf 6272559594774731063308) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147479) (lf 972874287541518372) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838725143) (lf 1035930175722176523) (lf 5838725143) (lf 5838725143)) (node (lf 4362477615) (lf 9371981919621785370682) (lf 4362477615) (lf 4362477615)) (node (lf 119860928987282) (lf 7305766414088694906892) (lf 119860928987282) (lf 119860928987282)) (node (lf 17248821441) (lf 8560145030894435418160) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 1117012562409111563) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592303) (lf 1117012562409111638) (lf 4362592303) (lf 4362592303)) (node (lf 1008928926708908190) (lf 1044936278552674324) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506477))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8264866511433774596240) (lf 9371954879332323426328) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15503777987) (lf 6125057697579801018376) (lf 15503777987) (lf 15503777987)) (node (lf 15973564586) (lf 8191147086930162090010) (lf 15973564586) (lf 15973564586))) (node (node (lf 82209907429036952849055752) (lf 1116976279532273688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 26941055131661) (lf 981879282807242796) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769924) (lf 828744804203675660) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 25233924200) (lf 7674638259462424887334) (lf 25233924200) (lf 25233924200))) (node (node (lf 84122774184073) (lf 1035933474257109003) (lf 84122774184073) (lf 84122774184073)) (node (lf 102266595197074) (lf 1035933474257289280) (lf 102266595197074) (lf 102266595197074)) (node (lf 1794139) (lf 1044953870201847820) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 999903583229689918) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 1144040757645852683) (lf 121506572230797) (lf 121506572230797)) (node (lf 1144019871287689374) (lf 9372063008604333998182) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 141302345490649) (lf 7010456384819777716246) (lf 141302345490649) (lf 141302345490649)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 4228112411) (lf 8264916047727113371672) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 1044931878828441648) (lf 106115557171361) (lf 106115557171361)) (node (lf 1594330349826490402) (lf 7305703369191469744150) (lf 1594330349826490402) (lf 1594330349826490402))) (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 303109) (lf 9150449837458353291292) (lf 303109) (lf 303109)) (node (lf 14564335753) (lf 972874285662470152) (lf 14564335753) (lf 14564335753)) (node (lf 7449976937) (lf 8560036935707285307424) (lf 7449976937) (lf 7449976937))) (node (node (lf 10403111059) (lf 1116978478823964700) (lf 10403111059) (lf 10403111059)) (node (lf 846771849111306380) (lf 864793388808405050) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893198023) (lf 828750301761896460) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 8560181054193896308774) (lf 2105565) (lf 2105565))) (node (node (lf 7969822190145161576596) (lf 5772050443) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1414197357364863018) (lf 1035940071327055948) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 15101305051) (lf 828750302298767380) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 1071978769453793374) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293663) (lf 8265006119719660945432) (lf 53330676293663) (lf 53330676293663)) (node (lf 6644342851) (lf 6051198663690790535176) (lf 6644342851) (lf 6644342851)) (node (lf 108203214782563847118569510) (lf 972886381230080022) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (node (lf 3288653861) (lf 8265123215508996046876) (lf 3288653861) (lf 3288653861)) (node (lf 120410282221763) (lf 8191246156226359771144) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 8560226086891635212320) (lf 974931) (lf 974931))) (node (node (lf 86321931657349) (lf 864793392096739386) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 981886979388653626) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 8781415867995595816972) (lf 14027432081) (lf 14027432081)) (node (lf 140204310257855) (lf 8191210146121038413866) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407060603027) (lf 126450683002887) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559227) (lf 1008926169741606996) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 6494019607249497178132) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 8781695123058330501190) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454623) (lf 1143997876692221976) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931139) (lf 8559964864919107715080) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 7453232287984164061210) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581133446) (lf 918817895927611416) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10994520702001000833034) (lf 864785692227010604) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12249124497688531386436) (lf 7231790286609372577804) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1040503) (lf 882806693040783396) (lf 1040503) (lf 1040503))) (node (node (lf 711652314142883974) (lf 918839882200645639) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362477613) (lf 8043699256020504772672) (lf 4362477613) (lf 4362477613)) (node (lf 186922681532436) (lf 8191237151226128269324) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227907) (lf 972886382974910512) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305635348) (lf 1035951068658057312) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228341807) (lf 1144037459110920278) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530023070) (lf 972886381095862292) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3424565))) (node (node (node (lf 106507) (lf 3408241) (lf 106507) (lf 106507)) (node (lf 8265006124671490523280) (lf 7084324429206577840156) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14564253893) (lf 7674584199774221926408) (lf 14564253893) (lf 14564253893)) (node (lf 892973) (lf 8560145018799807512602) (lf 892973) (lf 892973))) (node (node (lf 14026940557) (lf 774704906874748956) (lf 14026940557) (lf 14026940557)) (node (lf 59926403915789) (lf 1144008871808499756) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989720716) (lf 8781325796003048243212) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905775456441) (lf 855785095410728998) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119307817394327) (lf 1144019866924613643) (lf 119307817394327) (lf 119307817394327)) (node (lf 20669825044) (lf 8486484164185122619456) (lf 20669825044) (lf 20669825044)) (node (lf 12765696389844702937114) (lf 8781695091172493295628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244301) (lf 936856486981271620) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 6862891440528599253016) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 1071933685383413772) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 972865490508840982) (lf 141302345490593) (lf 141302345490593)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 7084387477402337886232) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 118761215451216) (lf 141300197695649) (lf 141300197695649)) (node (lf 15570862244) (lf 855785094336987158) (lf 15570862244) (lf 15570862244))) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 972891882010476680) (lf 855785093397463048) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7449944113) (lf 972874287273082912) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161240211) (lf 864785690750451723) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 9150449853951027707962) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 6494001588452941152268) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 8781587019075087368230) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 123154631229524) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 8486484170782192386124) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304989) (lf 6125057704176870785044) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 8560226103384309628990) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 2483200005) (lf 2483200005)) (node (lf 53330676293661) (lf 918817892505059352) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 7010429355525432049672) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 999917874599149590) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302673) (lf 9060401163) (lf 1302673) (lf 1302673)) (node (lf 7046832167) (lf 8486511165991677591580) (lf 7046832167) (lf 7046832167)) (node (lf 14698537163) (lf 1044953869933412360) (lf 14698537163) (lf 14698537163)) (node (lf 1666398940256026706) (lf 1071975469308297248) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 83572884127876) (lf 918836587893719098) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819226791) (lf 1144016568389910586) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 972874285930905612) (lf 1728595) (lf 1728595)) (node (lf 1153061708849987774) (lf 118759605272624) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120409073901723) (lf 136347495612427) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559197) (lf 1035951066443415636) (lf 12953559197) (lf 12953559197)) (node (lf 105785658223678075989245982) (lf 972874286467776532) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457321) (lf 8781650092559614853200) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 106113677893777) (lf 1116976278525362200) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 6125039683181291503624) (lf 1630279) (lf 1630279)) (node (lf 991337) (lf 7010528444612839030810) (lf 991337) (lf 991337))) (node (node (lf 3288473613) (lf 83571944112152) (lf 3288473613) (lf 3288473613)) (node (lf 11611234467) (lf 9150449846254446313516) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 972858892767887372) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114800375) (lf 8560226089090658467876) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253401) (lf 105558753935371) (lf 1253401) (lf 1253401)) (node (lf 864788446912544912) (lf 105558888316992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672326) (lf 8781541968785162420236) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 8560226095687728234544) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 1117015860944044043) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405471) (lf 8486511200076538052698) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556818464) (lf 972891878654083092) (lf 193520556818464) (lf 193520556818464)) (lf 3359031))) (node (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 2886000675) (lf 9150359765465805717532) (lf 2886000675) (lf 2886000675)) (node (lf 15638077639) (lf 6494001586253917896712) (lf 15638077639) (lf 15638077639)) (node (lf 7449927759) (lf 8560226083593100328986) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 918820094950866972) (lf 11879587985) (lf 11879587985)) (node (lf 11068532857727317475340) (lf 1144008871808516140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 6493947545257412608012) (lf 6376005711) (lf 6376005711)) (node (lf 141303956054201) (lf 936849888703545382) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88520954912905) (lf 112159246434380) (lf 88520954912905) (lf 88520954912905)) (node (lf 170432221659174) (lf 9371954901322555981888) (lf 170432221659174) (lf 170432221659174)) (node (lf 122610379350219) (lf 828744804740546580) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 999907981276201030) (lf 3162383) (lf 3162383))) (node (node (lf 6936696433977169445004) (lf 702645110525100056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441187619047604256) (lf 118757188919316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345441489) (lf 6493992586751244533782) (lf 141302345441489) (lf 141302345441489)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p39010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca8bdc33706cd45e61fc8244a2ef20243b4517580b601f43ae9162a2e71e7c4055171887212c28b7c1032191205644e8814a193020c19880d6901b03fc1374783817243240a8477f81721dfc3c1889b11161da4406806f000e11928b6c0670666035a8b5c0c322d303541b142b380ce0aca8b3c031012145960618366a2c713ec02d843908cd458602d84668f131e2405c515f80b605940a8515d817e456e0688362a2b31db4415515781a2032c15651558efe02e2440c8a311021afa8a9c14b167d454602d803700dd453e06880cb215142d605c90b504954536175835ea2970cd487950bb801e02e485d87548f8f215c3e35149821e451e032823102ad201e4458806a28b0a1418a5143821e05520acc06502b120463f98810a28310241b3513f821e04fa86dd0db017144f60af838ca277013c1849139850a0a723c0c781017142f61ca80b9217a069a89bd113080144d607a835ea26743b4122513180b6036c046806f225f1db43bb512d8a8e169c2ba510580ce4412895c33507e144a6068912085a701ec169512786a21002892c3cd07f5448e45887e991461fa2890c0bf06cd444607a9110a23f03fc1b3511d905e1fcc3be511b80a604fa3bdc7c710ae1dea88cc0f5061a0d7a88bc33306cd438603f80f5061a438288ac2690c21444e44887f8a2230c341b1510f86660ab2375c6eb221b1c5444788a31141442e3ec87bf90fa1efa857c0b9215e01ba867c0bf0196433a884c065021e0562883c543213d1d8e3b18838a20b0ccc8545049a092177a881c6cb0dd544061868208a1ff22c4423c8a3108d42261ac83fa8fcf42243f34891912622423c3c787017143f64218863116d20ce4518832a1f70fec847d08f0fcd1c9e36a85ad0e4d43e61ec8398915b22bc4569098a1ef03e40b98072a1eb145406b50f384560fd286cc0f121b10556032822f02a943c616a87c3817242ec3e147c191361f02877c0d301aa0fd2876c7b70edb222c3b650eb86e241ec1cc50e9915e1f9a873c1010c0209d2872c371212f425c3754775913a1dd27f4c6bf0e2a3fa443f50e38ece1c9a870c04f0145437e44e87c2a1bb08340e880b9011e436e3bf889b0ee5436603f80450145435e0228047040d1d7640880b90eba1e2286ac7830171434e05c84670f064346445880c88d710e42ad846aa19f011c03950cd810a432e28780d68f27222c3c950c98f26222c3c1478f91361e3a863c0b9215f42bc3b450c5867e430e03382ac8f4721bc3d150c190121eca85fc06300e51e7e44e879e9013226c40450bd8f3e42ee44e8780a1731ecc12350b781d2091405c90b5a15e1eca0e3c081038d42ce08781548f1b22743c650b181d609120e5c081022e072a857c89b0efd42b605f80c107e942ae033833f21530a0c156487b8d561d863b0887aa14f3f6c37450a5803200b414e4fdd8e4a1d9e4568767113f227c38a47e58102072a1f7c6cb1fb90fb61f780d107d91d963b287e4a0f741ec3f350a385161b1a850c2a71c15427e2a988390dda1d8e3b18896a13b08ec2ef509b812e13da0ebc1a103ad426636587d6a12f223c3eac8a30fa942562a08552a12703542ea507f8e2a178483f88a0a123408c017508f8ece1fd2846c6d70e4d422e12083fca1131d9c3fa83fca10f1fd43efc8af0fbd42161ac8ff6a1071774840c83320ff228c42e47d78e1a1c9a3afc7d707fa1d7c3fc507d915a41ee45787d2a0f30dcc812c715204a1f5a83bc5990e3941d62a09056a0e7052c1c05071854e0dfa441c8830d7d41be3d58835912620d2422c845115e1e9a836c6df0e7941ae080842c8f371d8c3cd5069909a218c3f75067915e2112832c2630c21418e3af87e30701418635f88491126220a82fc831107b22bc41e505d8f56416e44987d6a0b3168404b82610409415e36e814b0ac141561df871ca0a70cec17450518b3212ec277504f8e1a1c8c35488ad115e21d2826c6e920971774824c8911126217a823c7450e09411636b83d106fd410e2a08550a0830a1c14283b2a07f0a1418382e8a07b0f841d7503b80c603ec0395039822604e27fcc4431ff140de3a5870aa06b0ee41d95033817e030c2e750318e9240be1de871ca05b030c069826ea057203c3cac86f0f2918fe31f86c6a05308c40ae50278192033c017502591262292811c2870d8d408636f85cca03f01a438186e108e5407629080d6a037167427950198a26405e11385cea02b1d3438550138dc21c22808cafd07722cf2807c0f900c6062c039485191362142806c16d021e04ea805c59d09ed09de05e80cb04e509c613b80bf04e140262b2870aa00f1b7c383500586ce400e0688272a00303fc7ffc41b06cd3ff629688091136209a7fdc3370d293fe604285170985181630285fd0e3917ce2f985e90e391746113826d04de1d3c2f5871c89bf021421f84de8b9b174406985cc89bf137c28784c29fef1c541fd88a111461fda7fac5a11fe70f0438e4ff1877e3fbe2d0871c9fdb15cc7f5c715108a3fa6457889e9fcf0a241744fe585f63f8e38a87cd10fa229a7f0c59d0e393f7e299853b01ad3f7637587251fb722347ecc8af11593f5e36786ec9fab047c0e24fd38da21bb27e8c67706ae1ac27e7c711078e0e5a15ac28906720ad27e6c70f0b4e151c2b944d78cea135a7e5c3570cee0bea7e4c2a70595) (ReplayFast.packedGroup 6 0x253c4e592490e3a166c923524980f201dc1dd9247921e491611f81d8a47726ec36f89e90d921b0c03c923b139644b491c8848a47726ec91d894f076e40f40dc890f13461504376888f106604bc2a95243912220d437485512483195c91fc44b0c3548ee03c807b24760e7291ec235084d48ee3f5923991221bb291bc74f0e3948d62a18578a1e70cec1d490f2a46701fc07980d69ceb005414e4e358b32164a3c5c63510d61e2a6f8c051014937be6f782151c6937be6f88def043a39d26f8c21b042e087c6f84e358432085c71a517d844e04048be52318b3e0822917c03708ce48b68bb806ea4570114052460f8ace182630787170c1148a6088822103be070a913c0e1007a134404852258386071c08f858ca447013409f5221844a09d290fc10306c548762b785cea437144c2ea45e78bce1c7290cc02b0226045423986458c8a1b1a0fbc1f70e39485e301871ca42b0cd41b252138e961c72908c5650721483e22286c6a17b01ec19390bc8f0b01ec19383950f09483619a8409240d482e21084190e3948262a18572a40f040c1b3520589fe204a8b8c05322e221f2901c4150e39480601884d100de47fe897808ea3fb421c1fd51fb81f606120aac17902aa47e600a90be830b011c0c251f782f240ea8fac33706bd47ce19b8362a30f01948c351f1881e47be19a911ea3db08cc1f5400b872a0c9c3ce87c123da002c16c51ed872a085c0d351eb88120cd41b351e987be035a8f3c335046645fa8f2c23320391d663dc8758a3c710c423251e1821e05728d0c22f00ca46828efc247011e1dd43da51d98a4247628eec51d08e540761a1901ca3b743b412351d98e72470a8ebc029027d1dee01880db0ef547561b891d3a0f60e5a8e8c4d1011d473e06080bf07d547366ac862d1ac9472e1b887d50fee0fea8e4c63b08e5471e187871c881b103438e51c5a1d2227a85cc8132171470e1a18694a083410414e51c1839a05020c2c185217d46d68da83eaa37f10f423951bd803e0a728ddc39307d546e61c981a6a36f012485f51b586861cea8d9c62d236310c423351af8a2211ca8d6c3bf040546ae02780f3061e07dc05151a98e720d0c1f951a788b2186a421c55f1086219a8c0c7d320ce15ca8bac22f02b545c601481408ef702343bd82d4a2cf1c548b0c7ff07f9457e22086c6a2ab0864409513186861cbc1f950078e8a401a87cc7df0fa543ae3b3872282ff03e40bf90e3808e42fa86ec88921b721842ee50cfa19e055a846c823111140a60878156a00b01dc86d48af8e1a438a455c0dd21b922a62819174914f039c29648a580fa45c2235c50508d5228e03b9130914303fc802489d80d2460244dc20f22bd224e27e9160911701dc8b348878e2243aa441c71121f121f6029829c87df1c341f748738e1a4232438c065205101be02d806e8af71c3c2bd45778e1e15da2b9c70f0ae5069e03c81a6812301dc04842d580f60b520d4c079035106b603c81ac88cf0184233408d80ee0232256c07d09591196030846488d3018423441ab80f206aa0a8c05d02a112ae03e84aa895f01f4257408f80ee023a049c0770125135e29484d685b301ec16c44b180fa12c2391c70d0e450e5e38883968af31c3c2bc45758e1e15d21cec71107390e6e388839a87331c441cc47258e1a1c92394c70d0e510b5e03d82d680e70194039486f9126220a420c89310811f8e44987e28f7b224c3de48639146221a40ec8a310391f2645187c88f53228c3d4475791161d5a409c89b22a91d4e44d87529003226c40947ff90021ffa3f8c8010fe11f7640087dc8fa320043e847b190021ec2430c86310c12136431884c9087218c421483990c620e2411c86310451ebe43187ae81df21f4077486b90fa21aa410c87d10411d6e457875a90d322bc43447f38fe621ca42cc7f310b120be3f9882e90af215c438485590de21523dcc86f0f71185e44e86168eab22743aa4805913a201238ac8ab0e2922264548714910f228438a4885914e1c5243fc8a50e291afe44486be90cf221c35f478b910a1afa3adc87f0d7d185e433861681df1e2c077400f8eb6003a3acc759001d1d5e3ab800e8eab1d5400747538ea6003a8cfc20d233d46960788045217d443e033910ea25b1c3c89647278e1a1c9a829c08320a540e60299038a07f020c81f44c3810a130a055c07f0155029e03f80a68563019c15842af80ce0aba174c08305d13f9e0418fe682bb01940ae40a580fe0292051c07f014502a603f80a882af01940ab4fd581023f520e2c0810389070e04081c2839302040e442b580ce0ad28d1c7470e3946861a190f4a167057c884416d844601940b690b2a33f01e408581cf034d46763ec87cd90fa1f328cdc22302b701940ad42018e9e3f820ffc2010e3607fa87bc065044605cc87b51998e9e0ef47f050198bea40628cbc1f1009a050a8cac2270be209ba239c06908e5464e2f89191844e1752215d02d0ba9108e2158719084520663f98818a077012481d4073808e01ca8c7c7730f3b226c3ce42ad80ce00a4156518d81ea0d9a8c5c081045a45fa854c0672151462614183412185461e11180d68f8702fc06185d68f0b1f0c16c40b98f0a02e28c2c049201d460e2b38610a303040c28880d6a2ff040c8bec51301ad436e86d809095030f4454050f782ae005487b407382de)) (q (ReplayFast.packedGroup 6 0x199c4f442fd929e27642cf89a313d21d2c17e89cb03b227bc03c807d1376151c2db857b109e1fc4924871c929f0bf44e589a313d207644f7807900fa49cc42588210cce186c225845909ae262a497c44b0aa10bf64d189e90b36301438e874d12de1d2c4ec807700f6253c497867706ae0bf43e788230cce493c94cc61b08b2262a4a7c59b180a1c749579299129d4abe4d189e90e9a25bc3a589d903b227bc03c807b079a0e6c3f888b90e4e26ea94cc1b9134627a42cd8c050e3a1d2c4ec929900f201dc03d92af05c233f2959c33b07e5301603c807b07820eec497894f073a1fb43e6867718094aae19e903ea533166c4d189e903b227bc03c807b0e3a1d3494c896f040e08240dc8235129e0f343f3839aa533166c4d189e903b227bc03c807b0e961d344ec896f256624bc050898b0cea493c40d90e9255606e494c52b3934627a43a6896f03b227bc386807700f64ac633b83571fc60bf2957c59b03ce4aae0ec807900fa01ec95584bb0b223984335833d255b148434a52ab83b227bc386807d00ee262c33a8529211a1362954c0f70a794a9e3a692a5870a1c1a951c7b103b54a8644287610d614a7e07b80a6a53b1f741b8529590722222931c5a90bbd49562a088330aa1268e0ec89ef24c6223c4468833108e3f6494a898b24aa272c4d1928d097614fc338866b067a1a5428a85512537112c8285299929e4a5e1e6839aa52b498c44881d913de1c3433a887ea52719d4927528d8b321b2c25d858d251a19aa948c67b0e454a3e3a78606a51b19ec2d28722a5170f441c05289906a1542943c7eb20b60dca942c2e120694a0e1318426a4c31664930527f8b3649fa940c85d0bb949fe0dc858ea4fb1a7439152738b5215da929c07900fa48d42a192519092490e41a8552a4771b2c3764c0788b213da40fc33b07e10e8644786ec83b307643a389d900fa01dc1d087ed1042207c4c588c38a52209633a84d8903f07643a4896f0e8e27641d087ef0f5e491448790e90e2e230c03a807900fa01dc40f889f0cee24bc0508825139612ec33884f51a0e0b7c22b845d036e00ba40fc07900fa1c3c38889cb129e12ec0dc8c06874307643a389d9103e225c43083a12476272c2d285dd0a4614a44c5845920a148ee0ec83a10e5a169403c807d00f61c3c2bb884d111219dc497866d05c249421d0c3a113962096412888f103d20960ec874713b201e4423912d1375207e0ec874524c627a21d0c1d90e8a27a43a389d90e9225bc38b88c300ea0e8429f89bb13461b3c40f898b09761644338866b067a1a3441287ab248a243c0d980d7012e14dc279482583b21d1491c89e8903f07643a289e90e8e276403e80770a5219d4921881f09b10e860ec874713b21d244b7871700fa01dc2c6858f0976262c294867509b2209441087b1110a4914388927283b348ec4ec83a11396165c0ec43a1a4a61c3c1d0884d247627642ce898b24f719d444452538742212c42787f10f9a494c33b892f24f61c72929c07900ee01ec38e927b125e0bf41ab925312dd49ee03c807b07724942934c07700f649a293cc3b90e3949de88983fca4eb098412880d6a4e7253c0dc890ea4bb22447e95249877e0eec92e896f078e253a602c07700f60efc1e0896f125e23b61ab82fc874348ec4ec924924aa272c0ecc5c30742262c476858d0d821cfc1e2867524762764338871d073e253c38881d891db0e844c58675134648ec4ec85c311da1cfc39d83c50cd21c7460281d8a4b304bc0ed4c0580f201ec38892591809076603c807d00ee222438a87af10461fc426c925d0a46243c306823503b1498e32f86e90d9e26ea476c675247627642e1807d00ee1b0436486df0b1e26ec4f485410dda223c40e883309b2154c291860d0c0e159c476871d0256078c48743a1a47627642e183a124c312ec2c643a1897648ec4ec85c3118601d42c886c10e7e08ac39d83430d1a1c7406b83a10a724894130860ca4b30e844a7525580f201f4930524980f201f42cb9262a47701e403e924924aa48ec3f7884d24e548ee92a92492476243c2d09258a4774954924807900fa48ec4b792450f4e419c939c67513161664931d261139548ee92a9249247601e403e92630e7e169493987a720ce15dc4e5859924b149ce03c807724df076c09789a2a4b319d44c55255a4aa253c92c890f00f201ec937892f206225bc922839d24e343a43d3526f8cee492292ad2490e3a0ee492a526785c219b292cd2490e3a0f0492ac677125d492692a926712de49644a792490e3949b60c48202a4d71c5435986eca49301dc03d924907721eb449787cd24d30a5417f526780f201ec933894f24af1c4492b5267a4aa49961db871ca4c701e403d83c507360f844a75261a46a268a92fc2e10759497603c807b07760e6c4a75255a4aa49744875255a4be25bc92287ad0f62208492a89cb0e1e1c5292fd23b00f201f492c894f07c21cfc2d2925f139616642c0857f1316301c846924ea4bf01e403e870f1fd615da92ec07900fa166c2d089a31396262c91a924f24b7208442552598e2201e403d9257a38a0e7292ad24f0b32262a929c3b724a30e744a7524f80fa01dc925524da21a1bb2925c52909b1491e39b83aea48b01e403b9244a47726ec36f89e900f201f403b807b247625bc7e9888f0f521fa44238fcf1f9a) (q (ReplayFast.packedGroup 6 0x239c47a93dd27c61d349b886c311be17549f283c521b621ca9f2c8e7019602f47b783d9119e0edc1d78427033e08d413785e303722174471884722594f8e62888f5019e033406588d307e60f442ea8f6ea7c3436c3eb53df8cfa1c8a9eecc5111ea239c37c86d727ba436c39153dd80d2019c33d86530cfa23aa86dd0db116d4f6e1e8887327b30fec9ebc7ff1171326e15b8c9a980b0f0460253d18b3606e410153cf8faa0dca6c1c16502ce360a797c9b30482258276fc2a711d5314679787010ad631442448edea78f317c15f8c609f3f033405e83669ef70b041648e8c9dbf31441c38edf1ef63e7a9cbc3e120bf0edc2144f9f803a004409f806500c626cc4ce88e7025a052c6be8c330592361a7bdd3cf0bba4d2c42e4f5fa72a4e5a76fc7450dbe033c06593c70812173c39f4941928204b44674e3d8b361c7265dc06700c636746c982c1186932ce6e08c3b058236a263bc56120be1542628c0cd017a019c032806318a232ec78e8e3d057a3d7c1b3840906f23e7a628c6df279a01a4033806500c631dc6598c51190e18b44dc814b11d531de63b80cf019a032c05e806705920b0478d8eef0b9e0d9c1b18303206215fc3384c7780ce018c76f8f7b1d8e0b0463b4f7b80ce018c15d82c7190d3b7e033806319763c7415c8ede9e5f15ac3a286df019e033406580bd00d2019c0318059208e123c24a93d11eee3e247bd8eff194a173c15e82b9006e3cf476c8363061a0c0c9eb8d4b1e5e1c7403b83250b3615fc2c0826f1f0a39c475484cd0a0622aa9ebc0671dfe0194713840506f23daa9eac06900ca018c7118ca102ca3a9a9e9c2bd05723b329e8c063194a019c77f80cd017a0d9c15e8f3ca79f0a4431153cd80d2019c32853cb80d2018c65082bd1e754f262a093c520be415a9e3c74d019e033405e836326060ef483b53c5825a42529e1d0bf002e430a9e0c76f101e1194003806ea77f04740898202a7630ee41d7518f81c208640e9857123a2463c9d853bd8b3608229ddc807102d4ee63219308a76f3a8415e8e96a76b139c9d9c43f09854ec608581d303514ebe2c387e4a75b428c86153ab87763fba9d4c57103594e9e02e821d0f0d4e9605e80bb087e015401753a38b123fe29d0c11b02b90bf60f382fca73f20d43fc539d8782081491881110fc94e6e0328063273309a40ca5397918e04bc46d5395825204b448053938dc61cea9c8c6cd0dd14e3e3a7902ea35f128c8d784a6a71b1adc997538b8b3e18329c4c22525894e1e1028203009a029a955c671255619aa9c2c4bb09e94e0e16e866c89e71c5c25a84f2a70316a42b9508da11a135a9bfc3c101420c529bec45508b600ba9bdc3d107f94de602880aaa6ef0a448125375854e3c129b9c6e126e31d34382536f8faa0dd29b6ce131dd20de479c536b825642529b4c6630c354d9e01290c2a6cb199c382536386de1b1a9b0d2c70bbd4d7e1348196a6bb169433d874090cf219c41c8550a6b7168427953598b9e1d029abcd971b1a074466953458b2e4d129a3d34706e54d5603f808306294d4e0948372a6830efc03f808126814d466c881d119954d3e1ec83ee99cf339c67d83791a054a8e9518714a04b40941b8534d911e4d2e3ea8370a6930dc49a3c7dd11321bb29a1c6d126854d1604280810b8616429a1c71124994d062cf826304094cfe32b861ca67b04b499dc37326564cda99cc12d266f150c2a950738dba41ca99ac12f26670dcc3ed883921294cc636e814b0256158482f8552a65f154c996c37326571f7441d532980fe008c0098081027e07fa993c07f01060c5a992c013004a0a72991c8850ec21aa243dc87b11094c861e383d912f14c7e18a80c701760d9a3b2c7650dd14c7644287610d594c6e3888862a6331b4498c5063a0c622ca98cc3810dda1d963b28898a62f02140418670a62b16a42ba512f806201bc897888a8ec71d8c2a953138ec22212921d24310fd4c4694a8550a61f014405342f78faa218c17b8376a61b0a34363530b80f60c743c3530985060aba983c5d5260b02fc29e5303820614f213dc05f04f61d4a980c63308d14bfe0868782a5fb0b2478252fb8656087c86a52f981ea0c1405352f784560ea40e152f58da61c92979c0ff25e3089406b52ef81fe4bb611380d6a5d70cc41b152e986620c0c973c28505d14b961128335081e0faa971c0f9236d22b6456888ca5c3150c2ba52dfa58a035c04083b2a5bb13242638cd6a5b70d5c7fb52d98d564b5e3b08894a45b48b423252d5a1fe15d2969c10101e63372968c0310992023a967c57109554b363d18779011d4b2e10a810d034d4b2619a83eaa58f218444452c581060cec06b52c38bd607e413952c1823a1f923c1c05d0f054afe3a3873aa57b0d741de809906294aee18e827d05da0b5295cc50b0c52119a95bc229256b045c0ae52af84560ea419d83eaa5330ea4829436981ea029a1b0c36901820d82937d05b0ff1493e213924983ea1c7291ec3d9209f3f4c7ed87d6980b1684050820893df159c30549e99fb21c8a4ecc3c52479272e294904e929f15044a749bb8b5a268e393898b8bbe25be43088b6929f1c9c2a988351165243e2b4859f0c1515ee3a6871c85fb04440e1413d8286005409e41d983b21ebc03b82fd121e01e493741d983b227bc38688890af619d494c457b9346) (ReplayFast.packedGroup 6 0xe7e19d839ea7cf1d149f3506d8e8a41b27f3c3391fcd40b60bb902ca8db06e42c8546b837251a62c786c50765519e03c807b073951962909463867a035aa30d05d06e5517e29485dca8bb1c34442545b8e1a1c3c4ea54598d860eb29c5c2632715515e33087030c9a192c19f84772152187aa2ac3e10e79514e19982b28eff1dfc00180092459514620d8272a89f0a0c15845e3846a178a8f0c15b23c20672a26c0f70151512e29082330e72174aa24c7470e7d511e0298140a88b15042b15443820603fc304544181f60d9aa1fc12f129d4ebe08f93aea03b018c078901ca45703c491550a78d96429c391543d8866131c255543b87ea0fcc1db83b2a873047c2c587e4a86f08ac95a543580861142a19c5190b12174aa18c4b90cd550be1708310a85b19f439288b30fc60dfaa15c25b077e1d24213542980f2043410a90ba829310c427e84d1007a489c80287770292434423254278b420822a12c8010959508e0f080a4a843150c2a8541f906621742f2541d8e463f6c37651df8072477aa0dc35904954b1e96385e4a07f16240e2439f873e40faa0cc20f01d21e0aa0bc12f132946f620b871c9e2f08742ad81508bff0af478b45fb8bf64e3a185c30b237917e62fc85fea37b00448de541583aa0374047518f8082463a8efc1d523bd17fe2ff871ca8270bcc048541187761c72a07c80b281b2054256540b999a502615e8cd0a80f3e7c901c41d240550163ee8376a7f70af479f53f5992e0afc65f53ef8ab626ca456c8ad22054f9e36f8702a7c70adc6445097a12e0dca97fc01d0022057c09f5119a79e223a140c2810eb5326e64d8c8c9e5f244c11f8970915701e44554c59819602f462c4e49841e3922701c6cb0e4531de25d866a98cf028427b4c65881609d262cc18f04e931461dd83f0988f10e42554c3f842a4bfa612c1410325308e6118c2503a63162611c1d5039e308a619c0cb017a057c13a8c9886f74fd461f837b18661c0406680bd00ce15ac33288d306ce3b7c1ac8ee898674fd41bd8701187e032c05e801d0022057c13a8653827e32621bdc6531c060dec0b18165019630fc05e815f04ea057c00e8011027e32ea329c37b019630fc05e8e0302be09d403380650ca637ec1608df28ca7057c0338065003a00440b3813f1b0e0b046bd437b819630fc05e8e0302be09d406780cd00ce0194031801d00220dec62b8c551892173c09f8c33057e0aec9ca8c4b188e166c1af830b223208221bdc0cb187e02f4701815f04ea3144291806900ce018c0a5896113663cbc25093ef18da317c633844b27ce18b41bc837b18ee194c63250478dbe411a701d3f50ad6314470188e6a7a30eec9e84e0380d2018c29193e2987f4fd4628852300d2018c61f8e030e020e1447393e38942116429488d69c0730fc3a693f51c061c1437093e7280a4f8c03393fb1e0550162b588eaa20332047e3c03700de3ca622888050ed5386e00e80110ad604fa701d3f50ad630fc9fa8c510a46033c065806711ce1994247852911ae380c78190510b9d380e61f8ede993301940318fc6987f199c0af874d27ea314429180cf019601a4033806500c6007400884a10896501437c813f187e3ca42e78c991c060b24a038e0e9c07019c0328e1b1af6380c0b3841b1be5386e033816502c632ec20d8da89933019c031801d02be004409f8c39272a31ae1df8e3c987f4fd43a6806900c6314429184a10896501437c8e1b28120afc15d801d02be004409f8063220231ac61d840906f230fa635d101019e032c0318011003e05849ca8c6b1932502c6394c6b819e032c0318011003e106c6358c5d281717542e7829d0b3640c2880c01d02be004409f80cf01960194031801f186631546258c47272a173c20a841b053a166c880540980ca018ca038c569c3700740af8011027e019416082bd280e386c6c3841b02ce37eaa03c01d02be004409f940700ce018c6d981631919501e9e6814b27d1501638286c90dc24f9c9f18f2918ee4fee3168f9498ef26844dc8541029631da9fbc6651dbd4fd69fa93e727f548be3fb8eef86b21002763c431245d321e0338063190e3b1c1618eee98a34fdc9f38c5127f750043a293faa8070adc15c8c96a7ff32249ff8ec8a803033c06585d48ca746a432953ff85863bc29fec2a713414f9e06780cb27cd4fee3338702a7f30af470c53f798a24fd603393f11e420b043338fc2a7e70a9c4eb53f180c632f29f7c0cb017a018c0af824104ea31aa785c3d11e154fb615e8f60a7d719949f4c2a713714f9e36f85d49f8f3efc7e38c3d00ca018c9eec16118993f1e0328fbf00c6318a7dfcfbf02ca059c6bf4fbf9b2e058c6fa4fb3803a004409f4e4382ca3ab2660c0cb017a09d41df826e9933018c66082bf1931314662880cb019e17547df93dd1e52018c0328fb318aa0b047214fb398a2032c06785d51f7e4f740af8063003a00447d9813f0296310c7dac12d13293ece794815f02c60074008813f0582379a794c15f00ce0194031801d0022322c7068163027e36c2793cfb31e4e3c543148f289f673f1c7d9862b1f693f1e31686331f8d4f7638084951f113efe62880cf019a032c9ee93e70c4a12542b586950baa23d433e8fbea7cf4f742b5866511d54f762b593dc93d327a442d53e58dc219429f1c0691efd4f7662880cf0196)))) (q (q (ReplayFast.packedGroup 6 0x1b5c45755fb8b5216b452c55f9abbe0feaafbd08b2beb49bc1b955f38faa1e62af8c2a70c6957be3a2906d0a4251d28ebc01723ad54aea958560ab8b14642e752e1ab8a4b82af6c12d20f156060dc9580abd7419c7e655e9a41e11caaf3c12d2659488e10192230409579630d80570539578e2b595e18cce4f9a7edc6ed1fb61c92aefc7610ff557762d29516abb7035419e93598e924d62aecc11b02b1575e371873cabab54ac7e652d7a5ae1ac2ae9d0950ac257460b085deab9f0904a90d5210e2957361a986aaab970d5c43d531d86ae4c72ae4d0670ae9571e8419420ab8b212441a9420a02b15ac1c29014ab8716b49ef55c18b4a0f14a7355bf878a4222adec56b070d56eeaca95b980a2081aadbc5470b4e415aadad37d0c3556ceabc92b387664acc1d755b1805200b42a75519825a5462936c18f24d956be9b788b090eb18d4434c86910e90d561aa8349017156b61a886aaab5719f435555a986a24f6aad3c0c30ba9569609390baab4716942ee55a190061142acfc5a50e7d567643f959ba0b6558aaccc3310851565e4108836a097412c3764feb9fd64b82acac203040e03cc053526ba53a49aa98ac5432629564e22b8620a90b168404e9484ab231b5c39242fb86a60beaa16c6d72859563e1a883faab1b1d241c4401b8102006cabf558baaf20eb2ac4c5ad2791561e080909aa7f73c049fd8ca6aa971b2caa555858a32146ca8b55838a321752ac0c3bb2ae20ebc1128202aaff0ebc1d880832af155f60408083076155ee2ed8f5caaf30dac1b6802eaaef020403f8206aaeb096410480f1032955ce1f08426aae3080c10380f304e949ae44c926aaadf1d241f0873ea9bf169ca6f8fcc8e131984384556d8b5a436c70153d9a7b21c9296cd2d9220555aea6983d127b155a6a808620aacf408c14e54ef8a8e53baab2c56b2025558e14a8370aa631c3ca98556190c6557e3fb8400a8c308fca3081dcaabb14a404584d8a13b16b484e555b85e60ddaaacc7d5107d54ae4208848aa2f1d14a8b549d876e52743a4952aaaaf013405154a9a9521bbaaaac5470ae5554e1e88726aa0704a411c9502aaa32de41e88be6aa9f16dc2d48bd4aa9b3bfc15e8ca4aa971b343678bdaaa934124376554782525516a3081daaa87048c1b95541847e4deaa9fc3d11fed54f68259102aa770f448e555398a8e2ecaa9bc5430a822f3a84dc5a1213554d60f78316aa6704b42a955318a864c421d0c881074154be11f9502aa5b156c67053c381f64f0aa95c3e128b154a69968556aa4f16b43915525837e0fa42c786c10e7d51f6148844b28f9548e11f8400aa431ffc893551f85221872a8ec58b0d8d546e9a68fd2aa334cb49e255178dbe1ceaa8ac04f015551ae2cd83bb28d5544e22386c6a80b501438a5511876e15eaa87c10306bd5436360858eaa173f8c17f5509809e0292a83c345062154169c69346aa070f44a5c550185220dc2a7fc7db0fba20e438a86bb0aa952460979490a9fb127402584a4a2c3458445c5459a8b21cfaa7dc221044a0ec2a7cd035075a08ac0e254f78712064aa7ac09f062935166b58d450d4e35da837d06f212953cea5486eca9e31a642ee54ef8b6e15caa76c0d307e553ae42e909ca9d30ef42bd54e78e8a51d2a72c1a10739538e19d94e184560fc2a6fc847250153760cf839ca9b700ac00c813ea9b30dc4a6bd32b0aa153560968372a26f44dc3765107825a441aa69c6d707a21c92a68c24d01ad533e3a4873aa99b1c4483c54cb8dc61952a64c43f0c35531e142861ca91719649ef948b11654e4632c9390a98b11649b454c38452045c0e254c185221882a5fc291297b112c31054bba69a1bbaa5cc75f06e552761f0949ca96f14d430354b18cc252c2a5ac23f03b951eea3d8552a967198430d53df8da64f7aa58c6e10c9552be79e8e990bb63d02a56c5a90b5a2eb2a55c12f025a2822a54d36f111d529e2a19380a94b04bca5249f9825e04b44fc54a5847e528e1b9926f0801427e2a0909ea943416c42451e1a3c2066aa4fc35d063152763a49478a937034413a5499873a41ec1b849a38b5a0f3411f89a2a83f04bc11f941f2129525e29a85650c0d427e097909ea92b1994326549388b2188284fc6cf213d4e7e9cf9094a9231f741b9548f825e523688c8fd29ba3117414d86209b87370c6e887211b99522e4489102a91319f497a54878442035aa42c45d09ed280e096812f1405429e31690a6a9071c34431888f220552061ac92a0a8ff0cc41b3547d8aae51ee9958376a8f319a43a05477825e08fc6cd54758dbe1cfa6efcd9b1bbe176c6f152a3825e4a8a886d10d0ddd51ce2d690a6a7831b3c926539d8b3e4e7291ec6d7247942f610b90bc8f0b085c3c251df81ba477a9dbc0e727813dee7bd93b6a6eb19749ba52fb80be4bea983c513260d486628f92189153039c454545181fe5142a22c6cf2889407603f901ca82700eca0953c386664f0a9d4c21927514e162cc9384921f097448753018a164c028e8c0e123a14b0e11392c2a5e70cd497953318a824cc2900c0e1240111ae030846a914700c4451546d8b3651b2145c28b056150f627d943ca86708b4a195471845a40faa0ac0392829319e2d08c66a8df0f4443951a9846646a20aac0fb02a9222e06d888aa07b0edc81e50098e9640229d7c22d275d) (q (ReplayFast.packedGroup 6 0x48ca9b7c2d70ce2113430d861d00ae0a646a6859b087e136c28d80850d2a0334068802f036e4dba6a6c43f0a3602141e084c3276a16849bf833706ce02f407f802f180a0444102444d889a0b5c338851b0c323534a598639059a0f043a8871d0b4219c42cd84c300560a6422393629a9b19c428d869505360a6416b86710a36021406680c101a20cdc1a08d4d0b36130401781b70a9a4dbe2ea858e9a9b0f0418a937f0a7a19c416684c30ba600ac2238d4ca5eb1c047bb52d584fe1e127b8c3cd2911353614c865706de1b1c364866726fe0a443a88389238e07e48728d4d06b252bc77484d9854e2fa216bc671059a113426c82d69e6719d438a4f318a9a163a74cd36f10ed180e33a92a089b302849bf84bb066e0d9c05f8261273911361e08317062202548bd42d7859a0fb41e0859f0e3a484c338851b039a0a4414c829b07120b5c30d843f0986136c22684d90d16430c74c86029e5b0f1c8e54e998cbe35348e583c707a22d426a6cb5b170a272e33a877b8e1a4092301c2eb1e0a3ccc7b88f4304fe0cac18694411a9a1dec65544db8a360214360854d005e03349e6869489b30f041a28315012a19c428d82cd0b3e484c38e829905360b5c30d843f09860e24042844d0d16430c26c84db0a570afc1648c8089b73c1415e8caa89b3018c24690bf24ea035c2e2860e85af146c04282d7098213642a6802f019a14aa26cc4c10b3e146c042844d0d1618e4363836f277e007493a444d8b3e146c0428695019a00bc0db858f0bee1b949df86c685af146c261802b088e0dbc36386390dc90b361e082e10cda0b3416b81b90b3651a48d483b085af0b5c170866d0ce2146c26c84c3088e10fc30d8621004200b497a82cd010a12a41e0844d0d1e1a1c26d89cb218602fc04a8315068a4c0c07f8e990e2e199c32b82910712180c79681ff024654e41ba87d90fb61efc41c85531f922f12796c3a70b9e516274cc65705221c7410282090e8a067c09183890c060dd43ec87d30f7e419c2bc85471f922f62301cba117c22f9429482a71dfd1136170866d0ce2146c26c84c3087e186c01080850c06198c1e086952386030422683b08c070b5c16682e10cda19c428d84d9098610fc30d83c10e3a199c3a842d785c219b4338851b09b2130c21f861b0782167c38e874705ae198c7fd42d7859a136497a82e10ce219b428d84c3087e188430d83c10b3e484c38e8747052210bc010802d1ff202141758315012a0b5c2fc86030bde4b5438783890cae19eca008f311d323cec7968f3d1e82084c030807b09fa03ac2db846521a2435418d832521863ba2798c59f0cf61b5c79880d703620ec410183c5024656bc3924f318cf60d0c1d8819f1e6150065d58b850cea21ee1ac887aa5ab55445bc835923950b5e1c482d69e634b541ac8b7089b30b341708671010a19b41e080a10b4237449bf84b9062e0cdc14c8367017a03fc01781b504090b5e2ec84d9076206c406b831b07263cfc798940105ae1f043d95401839a0ec47b681e11d560fe4074821104914bd617086710cda146c261843f2497188430d865717c70a44a5d49cb875a271639a86c68a57198c34a44db8d1e035c1f4963c89b3198c8e1444d878206c40f780d707b70cdc18a42cd85c219b433880852c7650041ed963b05c219c4336851b2c6e0f0404284a90cf60b342618021087e58fc8f4861b0762195c0cf81b101ae0d6c18a808703de53a422695390af2212c4268821116e136426d88c317d9136e36b954f0e4513665cc92d5175511365f08bcf17422f9c2d686d50cea272a1edc2e10ce219b428d96372c721b0c04285a11ba24dfc25c90312af23fec33193cc859b1b9c17086710cda146cb1b83c1010a12a42618021087e188430d829123d20ec40d880d706b60c540f08423071a0b841e096372c7e47a41d881b101ae1a2caa5865706b60c54374888f108e057c043831b033e58ec33d82cd0af248d42a38baf24e62ed2166d54b0dd222347ec88950f7e223c40e96410cea136c26c82cd089a492a166c5290a4a14ac5ef89c7138a2f8c16692f507b642bab20cb9d174651cc5c942cd859a2f7a925cb8924962eda8f4c3dd23d10b3615382cca80358dc1e081b90b3651a41d8903128024792b1fc68f07c2035cb1ec1b1076158ee2cf938eac7302141e09035075a06c40dc83dd01ae008426193ab08224dfab1bc3c1012a0d7418a56358a3a1292a7ec4a529fa42fab19c1b90b2558c679f8f870d423e4ab17c0c1017e0fcab16c33507e558ae7a58cad057a3c22ae4d5c9113d43f636a90fd0e4558a63709628aa57151ca9556298e9615943328702a5ab1b542db854725aa1c8ab13c74b0ad24a92b12c6d51fb9588e319837cac430eec1f481b1075d460e29a9182ac3f15a41c355398a8654e229cc5390a62035ab0ec2952a35586e4188552ac3306e41d750fda1fa1582ae9c88f111a225c419883d10c2574a827c6cb209d585e120814b1be958560af838eac271f243fb56118b524c5487f8872ac1f447429643a18da20e82a95c6dd2a554cae9958554ac1b57243e9552b829654aab05c2a71c1d54aea958574aab30dccaac8560ac130f445f15607813a509ab02c387208d21be36e886eac07067c101498b93161f5a963c529258d58060b18e1893d327a42ef55ffa8de41f683e8370abfb) (ReplayFast.packedGroup 6 0x19ec32786e4933b0a9406580bd003a00441bd86df133a1be44e9856b027e385464c8cc1998209bc70ec59b0af5385e4eb858e93a70a944e985ad0b5226ba70ac8f50b5a237a4cec6df0dc2019c00e80111bb226549f4899d027e237c0968dae933b032c031801d002240541c291e1133a58f26ecc06700ca16b46ec90a113d9376603480670b5a156c4f682a71e25278e294898e93bb27c42d689bc93af032c00e92650e3a0efc0e1499d84b605024c2c06900ce3bec2ad8f0292d3058c0b08c6c92971c443ad47638ec61ba2495c55b000923061e3837e87df0a441688310854b2304152866313390a964c289dd0cbe2304152867b0d861b8c4f1934f07de25a44a583c5125626ce1dc925e933b4f3446049859182239e034806727c9230615280cf019a1a5446089dd13ae196c1bd806900ca007400895e30cce239c4d9899d027e04b46ec855b1b0d230615289d70d9a1bb444a886b0cb619ec44787d527e618d435c88630cea0dc43578984854b0a944ee88c113ae196c1bd85a52a2e278c46089d70cfa01a403286671c8a4fbc7db48c180d2019c332864e854b0a9446089d70d9a1bb444687df1c2a278c9f98749019e0334065801f06fe0f14335873d26b21d0433686c30b1215fc81e903105d1385636686ed111a3f6433e948912d20f644959267129525a632f83530cee4b62460c06900ce19fe331864e854b033405e896906ce0d6415288c10cfe278a460c06700d2193c33289dd0cae440c4468fd91c2919fe033806929960a964b480bd019a0d9c46089d70cfe385c4ee86cd0dda225444c87610ffe0a9270bc35900d201941bd85a52a2e278c33e8f5b27de387233fc9d712d20d6405e80cd06ce019c77a867d13c619fc4ee95dd06f51abe14894928cff25a44eb86cd0dda22643ff88950ec21efc05e80cd06ce0d6432d94971182019c1528ef10596123ca6042a586b2196ca4b806900ca018c02c82a50d5e3d5c79d8c951c2e3d6c24a8c59091e19fc7aa8e9b1ea2039c1078165006e42ba357d49700ca018c31986ab1eca1abc70e8c9d0cea123c07384011ea605942188fc6a92f01a40338f671eb218cc7794f478896148c2504e1592d20334065806900ce0194a6589b313c60fcc1e8946f1e8e156c70a54758b3a525a9dbc4fd276d515e3a49572a69b02849a6542f8b3658ca9c5c74f27154076119901ca8270ee4a1740df81be504a487c74b121d4b0e07992c2a49f1d14a3a4f318b363cc2916c70d2d11052602e814891370efc92742f78dc2515a002c165276e1e5444d800d000a48b217ad55b0e260bd417b955eaab7218c43f87f720b6556c20056bb86ba0d6c06b56a78e8e165cb5356b98fee4222a3ac6df0e760d0ca3a56b78f121fcc34246938dc61a4c39e52d7a5ae1bb2b5ac67510c55ace0978372ad63172430656af84d65aa293bd2770dd15ab621296ab866e4bbab54c3e507c6035ab53c5c30c1955ce1db9572abeb57d4b3256a5847e177ab51cdcb194e058c71456a18b5221caa4fc095293d5a7e3368fe70ca9048636086c30241006e1dd80c5018e0fcc00d569d81e2029a625c16702c2312ab4dc79f0ed55a661df826324615a5e2a18554ad2b08cc1f85693903e08941158204ad230a6430e549b8182526ab47c2210fc95a3610482050222446ab33d66717094f7601781b52afd3efe7df8c6327ba30f214bc29706e15a2e17683faad131c3c3888b44ad0f0a74648568585a20e5ab41c719041159b6042966cad0308cc1d7567f879a0e6290dd21b0b213cc60db8f30acfb17542c8567b86620cdc336567986620ba2b25c61d2c9655ee02b861a9d3f55ec74f51d1807a4742af2c2872bc959de1149675822e055ab39c22b0fc939d60148e74a7db32f49f68f20acdb10fc0174c41acda366c62081651b0959c61538bbeacdf04240a8566d98d2314c0b38df698d305840b18c68888f111c261475f8ebe0dc2b35c33f055d59a60f081e703394a2e36b928a987f156c61f5667878e2d42b32c3cd07f93aee75d8fa107f23d82b31cf6d1f1e1c847c956618366163ab1cc3d12c71597e5a485ad1679597633c8300a7a70a54a4c4c91992231d49e98ec4acb70a54165565996ce0f34599565782361b1ab2ac0c1017e0fc2b25c67122721872786d42116013246b258c9085af0b5c3364cb19e9e32c415e8f0caca7315c2ad8cb8aca30d041574fdb8d963f6aa0ec6cb28394dbe9b79570ac730f6458f54ada95a58e2b27cf011db60ae4653564d879a1f5c891839aac970b0c15b8c8093a7278c4e985a7138159266558f43057a3c12b23c209040e09343f2564581424d6ab21c67524ad59061e68396ac7f0f1c517563d8dee1bd40ae8198ac732ebc2db8bb6abf757ec53185b714b529a653496378b4e2982648cee927a63242adec36f22bd1dfe030877eab5f015409f555187b22c52aa5c3cd072e448c39454d18fc622caa57c59f242551a608981150d8d500638295bd0e054f9633093e4980f1684603539d84b25342295c52b1dd20b04648536f844e080a9a6c5a109e935be65f88a31add41f62cd858c9a9b252c2d6894489b74d34881444da0fa534a16bc44d0c3a0a6430d80570ce210fc16b851b010a0f046a6859b09b61c743a8939d26dd4efe33a88aea73b166c370868b279a1b1c0178113277e0474103858f044e))) (q (ReplayFast.packedGroup 6 0x177c09784310422142c31b46bd8dce0fdc36489c113561504372862527921bb4aa4888f111a225c419883d10c2425482185610abe17740978431029e13f431bc0eb048a4304233403f8ac6178c15280cf01961d2401f85cf0e6e165431b86c90d821af425d8e348d7b1bb444b8861017a004405285dd0bbe4d1c4a6852911fd18de2c089d68b2b1d24635403f8bc60a943a485630d8218dc01f85950b36385a2cac03f0d921bb444b88610d82032c05e801d0022070c2c785950e3616642ef80a5046a1b2400e801102821d2403280632a364d1c1488f5f03260a5435e8319062e1024a3c46bd924604bc47b403f817a004435e83bd077e028c01f4281834244b201fc6c90dda225c43085df0bba03ac065801d0fca223441e83f72a364d1c01f8281078a08444a68909120a151c2b0905706f226724a6c06700ca073c0ea8ce685031b2437186ed111a1f7c44b8861111e27242ee80eb05011af636486e30dda225c430888d0fbe223c35e83c50bba177c07589c905031c3c41e87df108e1fa43ea805906fe0e0415389b9129a151c7e6912d06e60dc41cb855f050210e4281803f064a50a24e4d07113911af6065801d0fca01946f787490d921b8c376889710c2223c41987d50dce0fdc2ee85df046a03ac213838d02be0dcc1b88291007e2674a5e86bc933b019c0318c8b1cb201bc0e791328d7b4fa482193fc8c6f1d242b185e30d920a941db83e128b21d041f083b70e9202f4376889710c2177c11a842905c247ca2b1c2a50bc6158c4ce8bf10c6e1b2437186ed111e20cc3ea86bd06e22684607c2910b551af636486e30dda223c3ea855b17e208742d2806900ce1af41b8829127fa188430e848f1e253036a4e858c8d7b057c1fb806900ce1af41538c0f1e251af615389848c6f057c3a486e30d921bb44478895111a20cc43587df132a26e410e85a527d219741bf83c50e8219ec31b86350a121af421d855308ca40acb374bf18d921bb444787d517e23d7c1b94bf18e921b241df8e3d17e2237c4d7910713292fc62d3814b11c526762b1821d054a178c36489d3133a27045f88d4d181a38547da9346981b15bc364815f0dda4d1c44781092cde505c3f487910f3e06a44414bf1933a274c2d285e30d921b0493f8905282e4d1a4cec2a50b5a178c3b2cfd7111e1f544198371052226ac2d5d4bd2085158e2f186e70d92158c2d58fd7111a1f7c37283832692019403182b90576198c62b46179fae223c41993c5135516ae2f185631382274c2d286c90d821bb498c888f07b21f546a6927f120a505c1b945638bc61b24371856313724fa432e87650705158e37182a50bc61b242d58bf11fae223c44687d50fbe0e0c2b185411341158e4ce883d0ac60a043ad843b08ce185c405499d80ca018c4ce4bf18bc61b24376888d0fbe0a9c1c1499d97e20ae41b8486f8a82157a313c633214d178e15280cf019626744de8dd51c12381c31385a50b9e1ccc39b8e450dc6279c3a489a50a821b24034806700ca018c7488db5181a3c94317886f0eb6219c42f88310896425424f81230a46178c0ca4db58d92019c0c48db5025e31ac4894db58a8236d484a4e91934a1504033801d002236b4a159095028236d64188db517f618bc3ad4e07933a3754704815f0dc6279c4de89a507ee01a40338065054e3c4c703814f181e3bea704c9bd134a019400e801111de04fc2b6814b025a36126d6c06500c6048c097819304b6244a607c06900c6019c6428189031e36b47488c01825e04c44f1c0e3048a1d66876806e8c4f26744de82a50eb2169c4e68dd50dc6279c4d286c900ce01942ad8c0f1c8a30043138e0f092a123c82889e31c11300603380651802150444087e10705391637182a713cd303e4f3806700ca42823acc99d137a0a946ea89a50a821b2437189e70eb220fc2b0814f10ba4f242ee85df01d6303c41d87dd06e60fdc0338063025e04c412287b70eda0a9c0378c8a981f03ac9e4854107ee019c0318551212a04bc12287b70eda0a9c8a88c8a8eb34f244778541118a0fdc034806700ca018c02c8833212a04bc09881271226096c1538f15191638346078e9508c2053c44080e3048a18543ac4dd5933a26f44d28541054a23141fb86c9019e032c033806300b2007400885d513e227746ea89cd1d36057c7a88e45092a123c7a987d70e460cbc621885d10be20cc4238841212a4c549c085610abe04c410a85031e76322c78d80e7215d3d4e2a0806500c622c445b8833108e21842a89095262a4e042ee85df024604bc0cf84c7046a244c4c78193077e16849364f518a8201a4033806500c63c8471f8f3b116222dc41988610aa217747a3c44b0a46127a74dc2a513ba033c06585d5134a007400888ef027e15b40968de29bab0a944ce89f113ba033c06585d5134a26f4360806700ca37547908e3f1d363cee36483790fad3756152899d13e2277406780cb0baa26f44d28541118a0fdc36486c100c6016400e80110ada057c722848f1d361f5c3918c4310ba20cc84a812f122649fc1ec895098870cbc2ee85df0a0203ac10880b910261ee43b48245039a04bc0a08c4322a2375274dc8b1116e1fa44198861212a177c091812f046a244c1df859b24fe080c4a8819f1105391603480631c8a22c445b883310c215447a385dc9c8b1b2403480670e46) (q (ReplayFast.packedGroup 6 0x43f462a8e0d1c7220fc285863301c620cc76390428547053c4f18cb71916053c36a870d06f20a8c150872727c222c407584fd110210ec85d45ab9d2a16ac6fc45e388c6033c06585d5054a01940318193046a178c4ee89a50c2f27c436a85410bbe217442f8833108242542b08dad12e216ac6da45e38ad608da231c617054908de06780cb0baa0a9411b84630bc5185e4778e1506f5178e032806303325a8c70a8f8e88c7033c06585d5054a118c30b923b111a3f6431385ad0bc61c9a313c61708c61b2c1528237019e032c2ea862713a6265435f88df025a4d1a35fc995247622643ff889710c2223c419806900ca018c0ca82350bca54142919417093e2414225825b0aa2258429f96651ba9189e034806700ca018c7d68f211c7e32f46f1941d209e189c28584690212086c0b1880f0f2a054230bc463046e033c06585d5007e01940318617137a26543bf88df025a361435f8c408eff033406580bd00ce018c953836707e6275cb1546bf819602f403388df04ea04b42058dd306f236ba30bc2a500ce019403185ad06f64fc47908e3f1bc6058c4778195046a16ae2d685df10b63f641bc872688c708dc01f80cd017a01a403280631382118c0ca82350b5627c41bd92a712ea0d9c1ac8e190ab63d5a2d5c9c1054a01a40318fd7111e225c41988611c2e26aa231c9c1019602f4032806311ea310413a841f08c6185c4f8446393820a941bd87030cca3762155c675211908de11b89c102464ccc4d542778d8a0eba11bc0cf019617541528067003a004400f8141027e07340af82370b5a4fc479082bd05723d84770829d05d60c344518d6c846f0074008813f054a048c01f8995046e16cc2d8950513ba4a9c0af80cd019601a4033806304ee06041f989d71d623e6c7848cad0546038c3bf4277819a032c1f989d71ed908de1bd95051379010e33a897e807f00fc15285ab121209dc1bd8c99195e307467389a5008608d42ef8e0910b9010e1bd86c9054a242437189e7134a15040af846108c62314033806300b2380c7978237048638243f0883f1c860aac2b0814d00850aae1bd88c50d921b0c06780cb00ce018c02c88c106fe25441e283cf0776387c40983af139a173c3b4819f19164544970404385560aa431890bb0d7e219c021929c9c3f1b0c3608e1e9c871b0c360870f0e2227344a88e1f837249fc1dd92469c131f544198c0f06e1380e2a085df10ba217c43287d510821ffc1b8856108020ff41bc82c318bd339e15280cb017a01946734c1d8b5609dc1bd803f19320a94364806500c6269470485410abe20fc42087d510be30741b94caf84ee0dec2d5803f1212033c06585d5195e36d64f880cd0196019c1f98f0a995f033c06585d504ee0dec2d589f1007e2424066806307e60f449ed82bd195d32662d5827706f626f213bc03f0b56242406680cb00d2019c13b89bd0dbe1b841f989b913820f4464c8f6d1f363c2437b862d1f45326636f803f054a032c05e801d00221be42b5813f04ea326470a4ce791de09d41c5961684ef36d42d582a513ba00fc37189e70d820e2415285a7139a169406680cb00d2019c0328e031c463bec1bc8ce707d649fc79782771d4d380e03380650ab60a9c7024db5854a00fc2d589090dbe1b846da856b1bb137be7be862d1e0136d615286df019602f403282751c2a09040a58df50df237da484c2a512e20dec36f89750b5a25822d5c03f12121b244b0951b05221bb444788330b562572631d4bd284124266da8909054a318c6f78e029c2f410c7a385e49c07238c2d388de98c71b2415286ed11321ffc373803f019602f4033806302be090413a84010716318c15e8e8e9b6b1b9c01f806500c600740088db50b36050413b8e0302be15b46204e03803a00440a086e700ca018c701948f29ee236a701c01d00220504032806329ee231a6dac6c9054a1bb444787e912121694360858f033e36d411f8e031baa381e1e383989c0700fc48486c10b4a36d41528241047e1b9c06680cb1bde0e2c463927f07d6233c1e38ce69bdf1b2401f8db5268e048c11a86e700ca018ca7b4dd5920a49fc4a24db58d92353637688990ffe3bba673c06900ca387c2ad8f688a9304242a4856092130a94484803f0d921bb444b88610dce01940319347183b048c2ef823529ed275e1e88960921300fc4eb89090e3e02f406582750dce033c03280630baa0e2c5f8ce2b1c8632a24ebc909007e234c4a6c3d1209d2426373803f12120e2c4a68c3311bd2536364892382464d1a484c909007e02f406582750dce0a94067838b124625d42ea88f504823ab2491c6c9054a1b9c01f86ed112e218444687df071602f406582750d8601a4371894d11a623ac49196a50e661cdc46393470246272446783c711823dcc3198f689393166cac0494d8d921b9c376888d0fbe223c3ea838b00ca018c64c8123129926761dd83ae929b052c1ba838305723132484c03f017a032c13a82a50dce1b2406785cf12121b8c1c5892380d2019c0328063183a38ac7bf8f0319523ab42ac816511d618c41d0490992ea23d4376824120911af6254866a8cff19d483c45e380ce019479083791c7d158e3f48398807f00fc2b182a50bc61af437386e500d2019ca0e867b0cfd18de2a0888f111a225cae988331fb220f4430909520864264701855f0bba) (ReplayFast.packedGroup 6 0x195665d86549f5b0f842124fa7a5ea3e9a7d1c67b0d513dfe343864a85ef1a1c17b4f738e1e21fa17bc74505ee41b27b4c5212d553d6e34395169eaf12eca364ed18a4214643354ecb845a5a0264dc6e30d0e193263dcecb193631ea765cecb057a0ae47684ecb9d960b0c7794df9842a083410c8df8989f016c6274ef586520c9418e8ef4989f01740308c4e9eab176c1244f5380b6039418e80b89ea300b4012801f002e0eecac54f478d9e169c8264f3b8b2e167c0e24f2f8e360c5278dc433095a3c569dd84509e170114b4e4f0987b20e5a759d51d0765391617083b1075a0474a3886709a2f3acc7228d169d9b044408a858e9d67075468b4eb183aa073c67d4b1d97060f6458e4ead842203ac3c448c18db60a9c4604ea79f9e0f1c87d4e9b9d363b747a182b71e093a6e74d82c505763ba274dcecd057e3b1274ac7492d521cfa748d3d726f5396630381010c15345e68b81cf1a013936015815c9c8b074c7264e43a6ce035a71fc2bd1a5138e601a806e9c3b329c0b28e289c3700c40464151821a054270cc10d0351385e1df82049c2b4c341744e0d8a3216249d94e0984560ea49124e038ade37de28c93b29bb3083c0b289e29bab4c348294dd38e72532a6dac321216936c6018806e9b5b08c49d04d99845a070a625c23102b5189e3138c4b1875361603d807919f93606016802b2b7935f60b08cd29af712343084d799df60de47b44abf878252ba54acabf140a090454a4d6d81f2088c13a4ce78e961842660c6610c3932ee1448339218532de08790ce995f03ec88b4c99aae2088c1014c8b808e04fa632c0f904e9315628b844308e531262d68c49048208fc4ff4c49946608ec5484c43866e45947fd4c1d8a1a14042ee4c018a1a1a125fcc5970b86163a53cc341056527c609693ce93db5acc53c41d7a0ba075a4f3d23f2085277628c84c293af13042c649d380ae59b24e0c4e3255126be42e88b124fa17724d5c74b0aca1c0a4ccd0690ae9254626b9597208525362b88e54928b18cc3158f8092831b5c83188729213088404081012195231611081c283ef07e40fb48bfa1460ac23bfc0330216073c07181a92d3601ba3b2c473005a0ac23adc5030872119235fc10b041a06a231bc11728e118c620984070e3918be07b850f09c6029400c84c28c4f059c0b28d7c8b67158c3fb4243ab3e177a11bc5b3046e237c121806500c63ecc2b696a28b670e34121c23711be010c01f82a506f61d142d2873f0486386c4ca812d0b66411c3138cbb0e8a169439f8241047625844828403267a38744d745b380ce1c0433293e91b55090eaf08042846f010c01f85b3046e0dec3a293e7200e169439f862706f60a9403480670486176c317814b0ab64fdc789462f80ce01940318c531c1638ec90693f88c4f032c05e8c648bc7048c9e842378bc6052c11b46179e020de47b645e38b6601941c68e288b67010c2b685b302961d1401f837b0b4a1cfc1e282a50b4e1b741c087e10faa20cc9e28e1b13320dcc01f874506f6169439f80cb017a4e542f189412ade09d49e845e38b36033406583930b560faa2d9c745007e0dec2d2873f054a169c4718e1b0b66178c46d8f5f266516ce15285a711c6033406580bd00d2019413a88d307d64f444638f5f047e36642ad8d7885470f14acf4237846e23ba121c06900ca37dc2ad8eb2846f3f5c44787d510660dc460788da808700fc1518043054a3f5c4468fd90d9e033c06585d500d2019411b870d0b5a1c9caa9941d0cf6090c2d983790c6638e22d9c06900ce019478a8e0d0c5e15643ad42438b5a1b3c31b806900ce19544d0423785461d94021c2a30086048c4e091192475010e11b82a30086189c4e08961247622643ff88bf054a01a4033806500c601640af89952a0a049c098894d0b6616c44eb83fd1fb60fec12183230f064354868876d00de31249808c4e808708dc15188bf13820a9406780cb0baa018c02c801d00220fdc30b862702be010c4ca89af24765074827888f112e20cc43094210896310a313c6e70ad9185e4e086e7019e032c2ea89d30ada010e36589950086189c91d9505111e505c3f489050c2e166c12d91ac8c4f14fc376888f106648fc2a840438d96195c374888f0fd220cc021853f0aa6505c482859b04b60efc101819f0372220c4a240438d96195c374888f0fd2520c30b858f0b32010a30bc19f11065414a0b8dd4854708dc15189bd1c360a8c4de82370c2e15ac46f461785463ed415189bd138200fc15280670c4e185c6d593eb26e1185e1518237137a0dec4e987010c2d189e4b089d72bed185e0af80cb017a0e1c66082a5197608ec48285e38b3616ae1df857a854716ac1518237007e0a94034806700ca1b740a585e306f616b44d58541025a4f146bf8bf91b0235ec41887010eb618c432889ec8bc70a8c0a580cf01961754152806513ba44f471545aba5fe0a8a231c6d520c61c9a151c237019e032c2ea82a508c60a8c2d5837b0312048c4d289f10c2e253c3138379130916ae2318237054a15ac4ee42a388c608dc06780cb0baa0a942f1856b031e019c03289f113ba26942d582a312e21afcaff82b727b51afe6da89708547189c462806900ce018c02c83f7029e0a8c1bc8c8b180236c2151c14d0a8250fc4a781310545189e2a086d500d2019c03280630ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x57c6671849519bd574e0c882c119994fa6334864ca6b303a4072915799924eec6104fffa6b242fa0c8c0bf01a2430c00b82830322057c85f8c211ffe4fa4672419181a2430c00b80bf22ae064485f552d8a1633928abcc21017e0344861828319960b0c66883671842334c1618cd1083610248ab8cc8a7d3332c16382c319c654b46685001a18633327ffccdf1ffe40046644fff82be03440b28cc51ffe574c6664fffabe23ffc6718165198a120c66c80e30416016c1178cd5065e08a4663807921aa4344afd848f27d2119aafdc63309063362800cfff19c6400466955f1abe2337a7ffc15f01a20b046668fff2ba63312af8c50b0a02336423e8cdc9fff05946648cd31ffe337aab8c55b08d13ffe7ff8ce3200303448008cd10d42125466e4fff817e034434f8fff19a1455e8ab8ce31842038c66a820b01a2016c8548cbb0566332c66786430c7a3364672850b287e1db471c552d817e034431e91f306ce0ad41de8316a2af455c61053f786060d8a8abd157058e0a0c6654289998a01ac9fb82890cd94fde1418ccb004a007ca9686492ae24fdc66c552d8512333c1418ccb005a009400f8edd19b2156c6708cdf0a42479439c82332a5a464ca158104abdf08bc0ae55dd8a323382ae9d0c300520562aded1051995461e07f9186a7e713ec21984aca7874fcc67253bb99a64eec9f88ce30316461466582c527863342acfc69d19b94fce34f8cd0a77733349f88ce327e63394ac78cd1277640ecacbc2bb1995563e9f8937aa7e73334ac793f319a1563e19b80f927de0d9a985c6252ae6337419c8ccf066633441a08ce500ba0c6c98588570d0a0354068871f0e4233842ea95818bda337aab9c33319a20d049f555718c7a338c06180bf018202ecab88c2101fa51bc9e3d3c719b955c631e82c719c5557e08c9656aab71a74671552d82063374a9680fb18420ae466680c12abe3364aad82aeaabf03fc66480fb18420594107807b00b6040c66e80d9000a156c71c8ce10ed21db4409943f065233548ec8ce4aab700b40618472aa5b13ec27e951d99b6315466c5507881246a2a7bc15f02ca055c66254bd8a0233728bbc2330e7219a48bb85d6a92f03f466e80fb19a2121ca14547989023372a37c06301f6035aa36c30306c1515e1088321102550fe03d832721a945be18f832519a245bc667542b8a2a1ce42f685d4a8531a9c6715231877648c2a0ed21d2879505e2048cd2a81b057466253f999960b1466853f7a3ca54b29f9ccd3230a0adc66553f18936337a9f7c41b19a54fae3508ce4a7d310c466b53e58d4233729e3c6a719a14eee0c58cd2a72b333c9578cc6a70312649bdc69f19c54dc615f82bd19c63084350849919b9064666f819119a54d9e7568cd2a3ef0b0c66550f782fa337a756cead02ea332410692b7198d3ab6105815a82ab055467182bb199647dc6694155890e33642498cd700f60cb402f86330a1610c487b8cc919a6055466a849908ce3ab466e535982f2334a9abd28707314d4631c86c6a69f0f0404a8208a68f563c93795629a2f345c9ab4b1d963a0f1c5a74ad187a22c72564cad115920f645704ad187a20f1c5685319ac7e28f26ffd6392ccd33b61ec8b1a98630ee46184ce999d20bc41768cec99d333a41778dfea62b2d9c0978a9694f752ac52b49f593ea04a40968a7a93eb284409789f4a603166cb3052b98b4213ba6edd2b91bb6133466e52b989a2131c66d525188624ae2897c0db225d491e0268140a47750344144f7b80aa050276ec51f08e5003600684649c7f347c76e8f05057232aa68fcd1f05820aec63a4d1f9d8a0b1c6404cb38e06587c3824c31a06a08ac1d64c2d940a04b45544c29986232cc61682bf185132ce16082c91a3d30c66a18e3f186114ae295964898db3dec9e38c6c98ff150c92885728ba7174c92380d698e732cc6398c45057a36ca63dc11d038531ce91d82bf187131be63d8c7f185631bc63d8c7f185631ca97fcb35078e2da259fcb3f078e2dca63fcc7b058a0b1c15d8c7e98df0afc63752f58252528a272c4e50afe37da89fc055227d4b861e68fb4a5b311d430d52a985225012953c5290bc94a76042808301020ec41da871b0d8a164a93ec12f20f149de2cf91a29d233a44a37525f810a01fc22c84f0a48f03240628085010259f291dc2c1059236a28f0d29521293b0e17882ef1b45391e04280830ce5364633b92da89bb022c26e4d89a6a23622689cd131c8e074c6c84c2b85820b241638ec2984f30ac8f08c2705da30b28f0c2ef05e231ca8d6d0a90c3945de2ea85970b2545ce1ec88aea27b1e9440c84b0a26707441234ead90223ab2647c083010231c61db83b088d711ac8b993a8985730ac63882f3191d3dfe3718f7e86df00b4015836ea23300ac2a58e351b3216320e0c02f038255fa885c02b05c20db49338671206a146c0e084c2a20f0b841dc941321f70c5c07a80a4a1db0d0c33650cf8a36470a865ca6d0a522922860c4b50cd5405e2c49016a17745dc3ad50af9012200a831c4a3094a418c2758df0a14f03fc18c50a381ce4542850c6d124ed4266560812f178142360968aaaa0c703dc07884a494d357ec5348a6ea0af1b6caf8504fa216596a826c3e12bde539c83683b70e925ab4a2b502b8d0e19b27edc3c71f9e0fec16895069f6f0f1c7dac7111fed) (q (ReplayFast.packedGroup 6 0x3332283c6430c7633346728379057a140466a8cd1114a3372258c1912186333416082bd19c6334431d969b19c90ed602f8cc5003a008c0c883b4823700ac08d8472876b479c0818cd522da58f208dc02901aa0abc666963918420b04058d63f19c501b619982ac80bf005405880c100be339419b8cd10682333415e8fff1841017e25880b1022e331c03c811b023212bc3208cd106620ccc6678ccd205a01b40aa8c2119a60b04671805f0c7e336202fcccd00be0644285878122ae038c66e8cc90836439c66f406da05a02c43208cd10666333402f8117198e0cd466a8331199e0e5408c83b5096201e425785070f02483466c863302aa334c61080e300da33240ba8a2aa41b02c406a802b08e540b608b8cc701621904668833519aa0cc466783950666333413f84af21be0b62320d371199a40b461080290232046c1648ce305621904363502d8162030400a8ffe896302c406a8117198e0074011820d042e332466a93bb25e60cfca058c208163008c25882ad199a21b46719649004600740c884b101ae03640588cd5055a333402f8117198e01e4257902d19ca18cc9b8850b19a24bcc664820d19a61e1c20488572c5e43de38f8684a05b008c1568ccd096221b467180b119aa046c08c93510d2a046408d89c4896312c40588cd5055a33348ab81ad19ba33949b88cd1114b483466944b1a6ce13e406180b119aa0ab4666805f022e331c03c84af0f1220642588ce526e23344a0b8366896313e428f85210a36336467088a519b502c61568ccd00be045c6638079095e085c05881ad096213e428f85210a361e2466c8ce119b62064452c571114912c605882ad199a046c08c802309624d44671886d83220afc1608cd128de3082258c0b1035a045c66382ad199a046c08c802b10da12c487b8cda896300ac058902d1dba33640d68117198e01e42578217055a333402f8119023621b43c4881908720644258856f0d8e1ccc2eb502d816206b408b8cc700f212bc10b82ad199a017c0158119023621b43c4881919c24b5466d8571096210e481652d5998e43de02f866925aa333a436c86d19c21424816cedd19b13b466688c01857a3082436c695047b1ccc36341ad803a008c0c880d922ae035c28a8cdc8163045c6638217055a33342578107003a008c0c88ce5035a03648ab80d719ba14442898cd919c218cc3908cdf016221b460040b1a2ae33742898ce10a1e336c2b880b10f4621540d485bb039a176411e902d199106b667281ad022e331c03c84af042e0ab4666805f0a0e1e2440c878710ae3b4467090f70c6618ac66c8ce318aa11fc66d847919ba15c4a1e8cd6a1ef1c842578c009da3334c87b8c4a8a0f142c283951c835b33941568ccd00be045c00e80230322557c371815b035a13e4286850119c233747ef85d4835b18946728cc7042e01e425787870172215c3d187b90d0a1c846708ed102be085c083801d0046064406b85d70baa15bc2ec8267035a33241e6824aad3b046436344af863600a486184aea7534ea466d513d8572332a257cccd064a333c1958cd52d3a0ea489e832d19ca06442578ce122df1ce48bb854d0bad12be6668325199e0cb4672866919b60cac66a969d0752331c1c9801d22de337405b81070ae24ea43d28819096212bc21c92dd19b211dc66f569d999a0c7c668819100460c6c89e832b19aa007406b8325199e00a4829835d07d544f6666832b19aa0c6c0c8969d07ea0cb4672851b19b6147c66c84390a4233841928ccf0656335405b810707260ea46638571227a4ea2b4ec32d0d1a33928b7c32d19ca064428a916ead371404285850719ba336466d808511395a268ab806ead03140419790d4acfb017c667807b0ed2204c669966799aa086c6628217198e045c1088cc9032205d40ab56618c763152b2dc343228303ec8a050f5866e43d2b2bd37119a1439e0bb90e6a3df595c10f821319aa3324a0b91eeacaf142c194807b2cc2596c3199656acb701ec194850b00c2455c3c4881110261da40c8965aacc301848ab87891022204c3b481910c4a596e4499571000e3314037815f02b50b5619482d48f0b18943c29657a8a633323c2c62509fa455c03081910c663394290833723b23354b2b90c901ae333c040827f0f0a331ab2bc0652ba70de4662446999a2338c34f8ce48323064461084692c7233620c8c191199a574c234964999b258fe2418cdea2af039c0759156ac73121466f523ba47614b2ae9c2c119c511a6ae98cdd0322333402f820b09fa11a4662822f0452088c66a8cc719920cac03c80eb21aa4344b1c8c2119be0a9c23382c10862338c2478cd6ac73574c66e84fd08d233141148cc700f2082c0c88ccd00be088c66480eb045e3354195962ba1aa46ce86891b319bd11a60c88ccd08d2156c67082332c3d46ce24d849119c646cc66b4469aba63374b158cc901d613f40c88ccd00be082cb1f8cd50456331c03c96392c9243548688468ac9358e4ae98cdd2c563324b1f8cd5046633842ed84fd01d600146108cdf03223334196832519ca333c248846919ae4344415852d0cd2376ab1cd5d319ba58ac66484fd01d600146108cdf032258e4666563f832258f61bc8cccac7318b4b19c49b19c558ae0c88ccd044a587e1bc8cd4ac2f0afc66655d3aba6308424b8cdeabf70af466655d3aba6) (ReplayFast.packedGroup 6 0x33549ac943e84fb19ec9f882d30c9e32ec13e446b8646435213ed3f119c60c2c66e848d19960b4c66c850b19ae10c4233880b21be03f466793f904fa0ccc234c36305d60b521dad5dd19b50b4e169851119ba0c2e9f8955a85a74fc4671931700c6017c1698cd1057e0b146668ccb00920a0c017843d0c350b4e98b8063032203ec864946f22da333c19a8ccd02aa574c66a42ad8a360cdca3742a189fa46c20d6d4530a3a3344239802d2ca24faa0bec17d02ad053e08190f480db3084036814f19a201a466c850319b6019c6668cd3017a13e415c8ccb0616501c2f984e10a7901b698b819100da0cdc8bf414f80ce57ea036cc2119a20af46668c2100da046e85491f680db0d04afd405f823633642348cc7023a047c02f850b0a12140c27e8ce519c2336c66e86c70e665604a19405f88d2331c02f8cc5095e041c00e8023032201b4670814f05420b4c67285bd0a42035c0d68cdd25a6462c07e8cc919a230840b29418835b0b4c67282ad199a01b4670801d004606b466493bb1ed23b420d6c2a105a633942de806d19c206b40a782ad199a046c66c805f198a0174257820f000a43548d98c2085a701b467082a1035a053c2348cc70236336402f8cc5095e041c00a801d004606441698cd1231633741da8cc9041e0014610946f01f6146485f8cdb02be01f43c143b585420b4c668805f198a0ab44528ccc85a70ab49b88ccc85430ab4666805f198a0a84672837919aa0cd4b2b42a1855a18fa0a7c06d19c2053c8ab9359035a337466880d50769053e02f8cc5029e0ab46668c3f19aa0a8419a834319a24dc467242a1854216f43208ce48543017c66282ad199a334c61f8cd519be11a4663805d095e06443c090df054211ac6688409255e0fac667839305a60bac1b0446b857a0afc2354c3f80be3314156963c8c83046c66c82ad199a18cc33d806d19c211a4663801d0046064403e81d919b614642c480d729961f0a156c2ad0c820ccc668935900be331419f8cd504364c2a42bc5210e72464a2dfc519202d06b600e8023032203648ab80d70a263372036c029035a33348628cd5035a33340368cd126b2017c662821d00520ac498590c2835b017c662837919aa30fc66485bf19a2046c66c81ad10ae16942348cc700be331425781070322334c20492af07e6333ca8b807b1afa038ca208c209afb08742ad96150f0530fe2df8cd110ae16fc668805f198a22961bc8cd519a6102488f41ad8b7e334402f8cc5043a046c66c855b08d2331c257810703220cdc0d685bd0f0622940af83791992335420780ff07d606d413648a58b7e334419b81ad00be331410e811b19b2156c25781070f0605946be83791842596c66a45bf80be331410e811b19b201742579359057a30849b88ce52c5616f603d807d22de333a234c4690b7911aeb198c2088d311ac6728469199a017c662807902363364257801d0046064419b81ad0b7e035ca3780ff020630846648cdd02ca13f46698c3f19c20de4a838cd48b7f11ac672805f198a085403c811b19b2017425784f90a3614843c48cdb19c220442df45bd88d6339402f8cc5042a01e408d8cd900ba12bc6689359205a1e2440885bd0a36148466d8ce10b7f10e42ad84648b7b33449ac805f198a0854257807900ba40b43c488590f02437c2348ccd19a60de466a88a508d633940cf802b002a0074011819121ce338487b8ccf1ffe11a4666827f0236336402f8cc50ab611ac6728215095e00ac0c8871f0e5e16fc2de856f0ae2336c26182d907260fac205840319921c742ed84e119b943de08d8cd900be33140c8819f08d6339466888a508d233341bc8cd519a6439c670855b26b20854257807900ba40b43c488590f021e7c08390f70e3e16fc2b8916f8cd2336a87bc19107ea19a41c993a8a1cf008c00e802b002a1ce48d483f5080655e48b783b2a05b017c6628469199a0de466a88a508d633940cf811b19b200ac00a801d00460644284850319c2336c39c86691fff0fd4abc943a914b11ac67284690c7f333402f8cc50686587a235c469199a017c662846b114a3344ac78c2106f218fc66a48a588d611a4666885780be331419a961e88d7046c66c8469199a18cc02f8cc5020e0074011819110ae03648ab935901ae337466883790a26143c66a8cd319c2336c20491bb08d5215e2348ccd2cae017c6628469199a334c1bc8cd5023633642858215095e01e402e878710ae18cc0c8840921ee0fca44ed16319b511a6234864180520ac2283c7390f8511a62348ce30c7a12c665d866c88d3017c08d819f0cae11a41a082ac88d30484325411b8a0e308402f8cc5003a008c2348ccd06f2335408d821d041e3384664851d25e6502208dc05f198a11a46668cd306f233542838c210962046c312805d095e00ac00a801d0046064431f864119a222742048cdd07e60fac8ab871f0dc655e41608ce30c761b1c672811f198e01e4b5b46418a0e300231fc335281111a608d80290c92190c88784688a0f017c66280290a0e18fc66a450782360074011819108e2121ca4b8ce301ae0d0c19a93c2896312c42838cd4896312c4610805f198a00a431fc379199a430cab994788a0f12c461084f9003a008c0c8949701ae0d0c6728481297912c627c811b00be33140118029032212c4060850719c60b241608cd122da))) (q (ReplayFast.packedGroup 6 0xf406e81d1259a06a266ac3a9275d334e17083b9062d334629486a8999f0f041014ccdabf21aaa665c2670c1d332636786cd1799331e096812915493316584852915d130fe042851925d9308629a900a98030edc2134a1f845a5712495c74f077e4a0a454c3bf076e070a452ce1d1d552276097952890db19e4045950a90170be43f9d19d06e11e9633d866c8f0f0b443364785895219ec335464187761902342c1351809193e331861c8c8349fca178ecb2b0518fe12781e502b604822dfc2330ba91446170867089c312ec33844ad814603dc828448181ee028a235c70f1fd511a627f821f10250ed61a192f0868303a423543399bda0744677432da6320f441ec8a1e85b30efc21442d589fe0384264857103521e943d188190ef212ac003808e85a71c5cb41428981d648120d6c0512cd90646288869482ab038c49540b181ea0c14975406d89ce4c3a02fc3a925ee4a643f2859b269d00d60368155184200d4666831f06560c9415c8cd119aa333c6658cd3081251b201ac06d016e017c66a8321006a334202fc06d016e017a036c06d19a2055461082bd199a01b4668828902aa308416991f680db0a240368cd90162030c06080bb0322040cb4d8cdd19ca13ec0d68cdb199a110c43691c919c506b60368cd909fe14046708ce50c9206b2036c15509fa142c2848cdd19ca01b467042d3850602c4060815518420abc1698cd10592338c9dc863d2a5a3362169c0b101820644081969b19ba339427e864919b10a2616982d5199a017e02f8cc50162036406081551842430c15990ab19960b0c1638cd119c6040c07f864319ba332466c828900090b56169805f198a02c406c80c3018202ec0aa8c2100b60af44368cd119c6334c08180ff081233746648165041e0b6440990d50ed243448a882d519ae001c153889308f2336216cc07b00f24e5216ac0b101b205540378c2085a7017c6628cd52c7a0b4c6688cd5006b05546109105199600d4058805f198a03fc66481650206337410d80d900b632ec667943f0eda5a22169c15518420b0c15e82d319960a0c66642d3816203040aa8c21057a400208dc5f10b7d017e02f819102b902c6058811b199a0554600417d8b02071208dc0b102360d0467293e502360d0467280b126f612040aa8c2102fa02c4a2791f682fb046c1a08ce50672333c03d833f19aa0c6c058848b19ae10c4312850b26b20554610805b00be0644669846719be43440be90d50436331208dc0b102aa046c61042ad82ee055a13ec4c5095902c666882ad19c609f40588ccd0c86514a058c2d319ba334413e806903220ed4058850109f6339466d8337010a035a058c3b519a209f403481910162339419b931701ad02c666880b105aa333c19282d319ba455c0aa8c2100b611a403d87870f8e1e243f9827f065a0cd434282d907b23352234ccd319a247acb3343b585aa333c13f832502aa308466982d319ba455c668827d00b6035427c851d0a3e3384672832d1d5a0874662432d80f61e1c3e3846885ab055461082b909c10b4e66882ad19c611fc13ec2ad2be20b4c66c80b1032233741968cdb05aa333c04190c922da333431f8065198a0554610827d11520cac327427d841e086c13e42d599b202c40aa8c2119ba0cb466d82d50c82333419283b511524d9c662464185a6064403383331c850b561968cdb19b2337416a911719990b5605881551842458c40590df04fe0c94454917b19a63394b3382d5066a4532196ccdd05a6017c0c8808522da33341968367066a33541bc940c8c7f06447cf90c8865b0b4c0c8808522da333466c832d19ca0cdc06b8065198a0ed666984092c3d0cb627e81551842455c058805b00be064419682b91996334c20d84091992335410884af199e59f4a1f90d108ce001ca7b806e85a7336406a82d306ce45a427c80b1055a0554610863f199a4fbc66480e32be233741da8ce50a42146c3208ce119b6434403e92fb0c9f505c66a43b582aa308419682b91996334c1818409199e599c8f788a9076919060aa8c212be2146c44e8cdc8c7f45a438d8cbb220a0c5a169c0d506ce480c669427d84fa3352058c2d3199a18fc8bd80b08c7f0b4c666863f23e602c6672863319b20ab4058463f855a338cb2482ad05a63334af88cdd05d6055461084fd0f0a18fc6678303227918fe670915702aa308402d807b064a09fca0b8cd5043e43c2288c51b0ce1120623f8cd885a71894a2942ad82aa308416082c72b7a333213ec40f1991055616986250a2205541568cd082ab14440aa8ce527e2338c98b80630322120466e851504f912069f8942885a74fc467184812c7233649f88ce305a6333431682ad057e3342156d63919b205546729317277633240318191029e0cdc156836719ba035c66d83f722ae13f4290843919c2119c10985db101e43443dc882b049614b40af92dd0b7b012c85f4511a7e2338c240c0fb01fa4f1a185c049227109f606b83412c2d05569f88ce302aa18a466c84812b3d05569f88ce304fa3334acb830b19ba09f466680fd270233442578ccf02aa334c662837919aa0cd48a044e199a2332c257c33127ed09f613e82d3a7e2338ca29944f27f109f61698cd90a164fc41858cdd091a335c218846721a2018433d93bb1992017c0c8864f04fa05746629105197642ac1078cd1199e) (q (ReplayFast.packedGroup 6 0x14247c08eaf1f1638b40aa8caa99f333e46c454798d3a1a9c7b252578342495a689c081290d33e668981d5039e33e2a3ac08b006951961f594cf07e9518e388944b8cea4092857c4d1007a10c415090af08a1341e03b807d1a0d511e36393c18b0a1464223511d87720eb2869c4fb099214b488e80909f4319d49e04f9b9f42156c7cd450b80c2142c8694e25a88e173a6f6ce271bda384a6fac7470d250ce62a683389bdb1a8471743398a9600ba16acdf51bda38946778e2b0672083416a54478bae1d1c39e543b8d3e3cf28c4d189096150ce33a85290d5a19eca8b85a528bd50ae33391a6a85318441138606a7df4fbc8a6516f8e8e5124305916f0c0d3deea238f7b0c41508e288851b24cd3926386871116a137ce0c4813c9bd737ac10682151be537ae7248deaa8330b7c33653d787720b8418a5155825e50127ccc08328c931ee03c9154951b08ac1d38c7a95032a049eb8a8c928b3e644a28f049d873b0c01a4f5d9f7a1a7c7ae5417ab660fb2a08c73d1ed21cfa9dec3ed1ed54aae95581fea59f0d8479e52aba77a072a8b0c07b063a4352697c07b00ee34ba1e5d16129110a5e1e08297154211641dc8ab30e361c643108291238e4aac2568371184212a455d87d32bd62b0214bc3c115662aac2a083b915161c444888915077a2a5ca088ac30db219d438a88851fd21ffc3ee87610c2618541ac8eef0cb60a5c3558ff70d6241e407592cf0a020f2cad254118cea0ee41e08a8b0e224ddc327540d8a364eca8fec675113d16ce0cf85b2a00340041fe48c1878e47f4460540b845a071aa04c7eb106a4cda834d06924e54fe63689096a7ef14a4358508b90ba1fdc120908b0546177a9e1c0e1278516ce2d983fca7e3146c2614e43844a390a889c34307e1440e1fe9113220529eea558a7b02522ab29eec011003a018c9ee53bb8c1605d411193baa7df1a2c33553ebad2256d296cc47f25b14f960d0960d06e526664cc8398a7c31b9c1c44a81a7ae2a029eec14103314f5e1e383d915314f1e663812f149d4f0e26484fb20094eee72c826d0c15075e1b9823903ad42369dd812921194eee52a812f140d3ae6386889f21d259fa751c23f2cc936566ce8c35059236526fdcd9d12d237ea74ecea31d3a1a7c75c4ea38d4e1a747514a83a7762a0c09689f6a77704bc0948a22a77308fc09794b88657188423c861c864f0cac1938ee4a753073cb325395823257ba9c0c3d90e4d4dee1ec88729c37083470d53718cee56b28b7c10122dd462e2ce918a8eff08343bf5367846650aa9acc5092ae1446636a9526896f12dc88c4e45877239127a9c07b1ea54c161df949ea5fb0344982517f857a4bf2623c503188d36c626393f29adb1d348bf4ccb8a76332a65bc4fd23c50ab611182ac9383036c6d8416f82de32da0b9c1731ad91afe28789c0804f073c35f401b804e006a98ec74b28e93a363a38e8c9b0b01dc6c241cb8452072a98cc3bb27b94c2e33b931ca60b0f8caed401b8026006a8c1c59d23054c062e59524a5e3166ca0852ed8cd619c428f9462a5d703cc6f8513381e6508a50fc589143d424602990909c3703748994151842a0542208c2ef1c3507ae11592c482fb08b408881eb02f9101620284110e394b762ce853508b213ba96ac33f0565132e2a188892a6221342658572a5a7148c25492b8a59f0d3c34086aaa59b16b49f052a58b5a3a42941c3c520e518d636286c12ade161c81e42a9841e10c402087b70f6643443ab881305420aa430a86810c6949fe33e93229c231d2470852518db641c2906c3ab29ea55e28b9c5ad22e547ae0a591eaa09341247eb52058dc247dea58865123e7462430e51bf894e46fc25251ef8cca4dca215c227085547ae1ec84629d2308fc7484cd18cea33428e4c6d5079a44949eb87d6a37716748d151b583425722832c59f20c946ce0919602a363112c9b4518b8ace52da8bfc6e1254945ee33b887ea2df14541da516d8cca559217dc67705f51236308848d032945a62cc84b708ae13d27f1c08b1fc60c028b1c6870cd5455e1dd859b037256528a6c6710cd643c619e86949bfb01ec8784ce99bfa33a4675514181fe09d289ec36f241d445e1ac87f7224943de0a5838299b3052c66c428f85ce0a3a87ac3e10d0e41b2873ce8f1c0a059464050c59dca0e5477b50ab8df61c72816c12920f1405e0e793609c23384439f5001a10e0dfa7ffc3e11c2255ba301c5290c053fae36d837e9f5b1d241db8fac8ebb01843ae4ed1879a1c9a628c34304661ce47688c510e7208cc1a185210bae06e41fa400589fa00127cfc20f048d31461028e1718a13b462cd859f28951dfe0b3877e9d5b04a40968a8e895b13843109385009e0c24256463d8c7a29e2746c6e30b8e1a4439d462388b2188a708c749084e10947b4873c8ac7158c45841c983860724116858c9bfb021c6748dfd05e63842616cc2d025e04a45294e8981e602a2743c74f24c90c2e181830a9c8746d439f44cb898e132c86e4e1d8a0a4b3a6bec0d326093396102804d0405338e029804f040d338605d80c504e5337e1dc82e122160b34a7c4cdd8222071266dc04d0149336609481692be60dca4f4c5a913d1318633883170a364ed262fc5c52601317662e8c5f18c20ae47464c5f85860adc62f4c5d9d12317415e8e868ebb4944285875c99af) (ReplayFast.packedGroup 6 0x32047478eff091e23d40718ef90b863f1c263955511c5066e45d88a503363f4c4468fd90da201a4033806511be38a47808f7d06f2247476f855b0fae3e3c6e988f49177066c47788a580b2004403280632d4600740cd835f1149219e2a088668c4f052caac435f84c604e2154c97b12fe4dac47f40e5ac0236fa02cc0e511760164333839081cb007c00880e500ce018c05e80cd06be25620cccc6d03aa30a2072c06700c6033405e836701ca22ec02c82a900ca0d641c8819918da3ecc31341999176032c05e8275157e09b2072c8bb046e22ec02c8bf501ca23d4af0839081cb0aa445d8bf506b2033405e83670332239c07288ea97eb016445d9210930b04344c249cd89fa11924dcc56f0985262699b85b910a643448f184650a8a15524c2c56f035125d62ad8e0a92e30f1cb458fce92db019c03182c327c5226630d861d08b20a441b887dd11324e444c48fa1137125763879078917b0f044ae48bb917622f24aec0a10631256614e8c6e926f0f444dd48bd80b2033405e8367071215ac0338063192e3bc416086671ec502b6056806e91770d6415448658e8e575a13dc141032906661c4805881cb033c066871f0cfa1a547b2405992ba016446d8059055206644ca8fd7111e1f54032806301ca550c0c940e5846a26547eb88990ffe019c0318401068a0394a8d419992b201664ae88bd0552019403189370246016411b8193046a06643688d4c83330aa445e895d126e0164031806502460a9411b8193046a06644de85a7139a3bbc3fe88610bca4a9c291898f0fee20cc94d90428333019c03185df10ba21943ea87ff08020d141b880e58522324205ac6d12a9101660938131025e048c03380650bb206642b388ef11be1b3c7eb854111321ffc02c85a504f6039405a843b930a381205ac06f0ede1ee445d806900ca10ec05a8509048e388c1bc83fc81cb038c0729136887701bc3b7876d0f724bec1fe83a18426091a13dc06900ca018c626855b194101667eb88990ffe223441e86cf1176176403380630abe158402c83fd07f6083c07482470f6e1ecc3b6806f17ea3204a8d83a1087609ea02cc8bb0bb2019c031805904360de464089850be217b41e78e8f1dfe038c27e90b8833317640cc88ef11be019403186cf1c52329c4b6820f01c61d64123496d80ce018c89b834527f5066e0328063033524de45e896c833724dc0cd496daa0a259699989bc92bb22f4034806500c60074008815f12ba04fcb518fbf186617c44b089bd025a35fc6e2855b1b9925867e989f1111d2576033806500c625644ca951b0296313415c8e0492b322f44d246178c2e38a249bc25d27b924767b6806706f23c021bec06900ce01941be48bd917a401c469c56b0aca08da45ec0cd017a0d9c15480cb00ce01941f9835926d90df66bc8e3085530aa41be89710a93199c804854886fb0df44b682a9019a02f4033806306ce4e44648886b911e1d8e148934a86fb198c1be4549a08e010a1bec2a9019a02f4033806306ce14aa1bdc06700c63242154c37d06f625c432f8763072225c44b082a50d9e1ba4446883d112a21ac4478847106622f402c815f12ba24742a09549212a25947a38575208615842af820f01d6152429381cf055209123b1c763019a02f41b3837d00ce018c469856727d91d8e1bd89710cbe258436786e9111a20f4447883306fa3c944ba89370b862594a7a876312b9234e1bd83908ec7151c367806900ca018c3b190430ac2048c225849f0bea065463488d2926f0dec4b8865f06fa033c06585cf123b0a944b889610d9e1ba444b886128be2564447883312ba410c825844b0a4641421bdcf2512ea0df41bd86cd8aca57821bec6cd12da196c06680bd06fa25c4792897506ce033c4b0806900ce0194031801d2bc2578ca1586670aca316446989590a7a1874b298c6d054a14a488d8d828d9b0df44b88f2512ea1d1436f96290cca1c0c2b5823686fb3c944ba837d12da143603480670d0e532a1bec5a51e4a25d436686590dd222343ef883d1f6219ec28682a50e8e1d044b083c506fa159c469895d0296588ca22437d9e4a25d433d87470e820f144b0806900ca2474469814b06fa18cc71b491d9e4a25d43a3873b019a032c3a083eb24ce1b040678021003e462c336866b25322fe4261450d9f621a04286867b0d9a19649c2815f12c2169c2d7896518ee1ba444b8861111e207445e80bd00b200444ac8675254e14a496b80e9068a204c3d98245039a4c6c052866b126e4f5c254955d12394e162ec82369f63258436686590dd222543b0888f106616949c282a51f62234c9e2895ca70b33442d3895912ca12ec338895d2086112c9c290510a461aa433b891d061218827d8c06912c21b3432c86e9112a1d8444788331e4a25d403187470ace462c4ac86750d52148c24f844b20862572792cf2529793e6e7cd8e329e4b3c949f089709e4b1c7c06780cd00d2019cb14856512da1a5433e8fb11e4a18b43338fc4a9eb159c1c854bd8e3e010aa5cc6c5067252de17383b2a9630154adc54ab85c20ec4119871d2262499a70ac6c7075638527ffc3b707c255f47ff4e11ad5238420ccc06300ca0662a4fc66b0ce20cf470a5497989645d4a735487a9fe0dca434c8690d553e06333861e9d5f0a0c30e4d89a3ca30fc3354cab8992222a0aacf951f02)))) (q (q (ReplayFast.packedGroup 6 0x4461f4c11802243320d6c0110359274e00889d2829f00440a743b580220ed20e0c0110381174e00885d2981b004474a4c018022562a5fac0112d752fc600896a893af0044b574909802224224dec0111ed126960089318934300449ce4995802247a229cc0110a71263e008957893130044abf497f80224df24bdc011271125b600890c892cb0044977495980224b12491c01125bd247600892f2922700449194905802249d2480c01122f923fe00891e491ef00448f340d78022035a47ac0111fbd00be008802e91df08fc77748eb8cea4b1a473c5c324c1238e294867521b9237e912859091b700440508c0518ce4d34484820691af0fec168834526fd234e98886b72499233e00886e31d1a3a52463c56904ba339a452c3c5073122661df85a10af521a605083168e0f3dfc7fc916283b7068404581da8ddf19d4a98454f877a10b22a4c68d2a2d14361dc94aa88c346a433640ab81564de40278620889f59ec89a443b8b2e484a20ac5210ba90df61dd81b907610dee2cc84bb09c238242c8435f80220ce44eb802e82730db409c42a98022170c9a2916f04850a96343926684f70d8460942438b864afa11bc7130d720d640cdc86920ad062632d82a7182104ae2cc926481970b443d24069aade1b042cb8c0c80cf1a1c9c94065825e425441d87dd052a0dd2031c5c30e8e182a02cd68f041100fe3878fec80430ea40e3401f81fe51fa00ed55f02ad004602c802103120e14008803f2c523b7c034801f00ce018c6448ec9058e199c7914011802201640108189070a007409f8069007e007c03280631882032c1318f5f033501a64698020807f0164010874d025600fa00fc059004206241c28237003e004402c802103120a74473838500ce018c55f8fb31ebe01a447588d30cce032c639406980b200840c48385003e004414e8abf1ebe3ecc034806711a6199c6eb8daf0c5a37920c4c549004100fe01f88d30e0d04ae0108059070a08da067c431089d032e02c806500c65a8c05ac41b1881010ea2f8cd10b4a19eca674021816a1c5c09582a500b20194031801d002200fc0c4835f008600842cd814101961b44376889710c2033c0ca82350816090a067c12b016a00842cd80cb0da21bb44478833118e00fc033924b0896123c9e6904327fa268432e8c111131032e4d28913266a26f2010c0590256010c01f80cf0196008400e801f0b9e153cab79362831302d40958237031226f413d806500c6064c091837c84f7016412d8913266a26920c4c043007e0a9436886ed112e21840c486d1046e019403189230325062602c8717046a177c2d2873f081e0dec066c2912a3502f67708cbd05723c8205ac12b11b602d438e805900ce018c008801f077a105c20c9686816b0334095843b054a016406580bd00ce018c00e801108c209ec2b6818902be00fc02187490552233c28683bd11521054051819b18ba30ac45280b48a1b04ac2868058816b01641fb89131202241436786ef0a8202d4447888d106620f484a856100663762467c0590e920fdc065806700c600742d2956f0e7e070c204819b18ba31bc01985db042612544f18c87039e0ae4729427b825610ec13d823688c304ac21d806500c600740088141032608da066c12b00b2235c46f88cf025611842b6843b11c60624a03819b0e3a016406680cb017a018c00e8011003e0ef445483b701460ba46118c2711ed238e467812b08c215b421d806500c600740088c2491bf0aa409588db80b2235e3a48042919f04ac230856d031e0164033806300861d24154920b19211186095843b00b2033c065806900ca018c6298cb5119e156c65e85d50e920d7c13d82a927ba31e4a288460919f26f4463c995291e241213dc06500c60074008827a91771e549db48ad8dae0f644c548a583aa073c75882bd19fd194e22590428abf0a9ca16450d80861d2438e42a98022007c154829c88c325b464b443b80b204ac021874920a90df64b289a486bf04ac11b419b80ce018c0cd835f18720adc61d435f85720b0c6d442a9a05e01620cdc06700c6367c61b82bd1b45051e39c866a825701640a3812b071a4e6c008801d028205562cf83bf246d051e0958567071904ae06680bd00ce0194031819b0ace0554154812b137a052c7028c4d057a0ae41608e131c0238b41b1830d092a123c6108cef1c4e3884268898e8257159c033806500c63f4c0958147029638141608c4c8553007400885f10ca5051e7e9888f1066159c02c80cd017a019c03280630256052c7028c4d1c5a0af415c8495091e384c700938b1c4e38841b1830d184233bc26882a88257225c3cd888f106617640348065132a1184095814706be388c1bc837c828f051c715821302d104ae02c806500c6048c0958fbf04c624121afc5d900b20194031801d002210ec6e6835f17e10df602c93d506fa103c9e5446180d2019c03280631c0a3bec6408f03028e058c21dc509131105560cd856700ce019447788df08c2055476f843a82ab143432f856711b6016447a870d02aa098ca4788c682ab237c034806500c6157c33181548abf14d47d088d688c3066c2b388ef0cbe01643a785a50be2118428688f5115a48f41e28c01119d11860cd856711be23bc7e9888d107a1b4446d85410b4a157c2f885ed111e211c033806311d63b7c9ba948b08c2) (q (ReplayFast.packedGroup 6 0xf942e754aba95640c2a7ac51922c553b61ad841b299723d430854bd897616642c8872d18ed42161e39084a9731b6c36e8bd89d5f0ac47c18eae91cf018c47382a8a95715fca67548b8cee19d4574547fa5fa4b9aa3cc6772b95289e3878711144d14e629c901aa8af544c27a5451a12a2f3aa22cbb317760a045e0542d88ba188290ad2150e81505eb1a91bea823146c39d54078ce219ac34792e6a2fb45f421f8670a7d71c6c38c93eb0c19500e395866aa7ff0ba482980d101aa1a3c7128742a7fb19a439e53edace61f941168740a7d7125430553e3a2ea312c39f53e1878e28b29eec4bd0d1a19aa6d0cec31b414c6639989dd0cd537de6fb93189ca719b40418e53005d4e4619d866ca45314848a648e78d8248a45fc437b8b86239c1bd924a965b1c445964ceda7220f4467653cdac122dd29bad375279a090456053d58e1a1c3c5f34ae5a8422b929e6ca3b26ea2a5a9e5c457005d4ede43187150fee1fc47ed53a98cf631da9b1cc5f01ad0d96081836487e70eb41f98ce9875a08ac1d94c2799d2058c6134dfba6c6281a4b4cdfb12d231121b2d67b06c92c4e1ec83d116254e760dc859b0a9613042c9539b81aa53b29c8cb4b078e2dfa9c5c0c101861a5259fcb3f07b20f4458b50eb8e1a43aa9c4c67715ed11b6221846d229943ee87d8310a5ff4bfc9c2c3d12aa14df63388ebd0cd54dd611d823916f94dae2eb8608a6c729b411f8a3aa6972fbc5f485ad17b14c7e8258a38a6331a343a052258e1e1c445a14f6b897219c26f2ce271ed60de477f4cbf9bca489465f52fb81165972504c3d9141137ee6fd816702ca361a0ccc19918e5315e1538a0492d325a462b52f385920b047b0910f1e413e0e65d863d0cd93b3e767862b0c5a3e0a767cefb0c523c1a75ec33d05d1382e0c8866c9b5f3af465f81651c8131e69ff940318f20af476740e59b5e0af40724daf9b5e058c70550b581ba42d2178cec51a420bc477252ef9ede38ac1bc8f02a5db0304068826ea2b7456c1374fc5806600c401a4fbb81c6092a7aecf5d1f8a3d8c3508fbaa5bf156c7c152d7820214f2963c90519c94b1636786eaa57f59fc9d48372a54f1ba4447929d8faa558a85bc08300fe4c7a60ec5972345018e2cb80628d6314a433a8cd1254e517c3588c1d0646084c85b529b878e4222850d56315ed381e1e38e07039e428293ac97f0c4149be1688f08a4db0d4c56b5255917a007c4344ead964614a459749f993f23ab4518524b8d8251220ddc09501ad008e01181baa3cb4a748f245c58b2e1712208c0db08213d560758f54800b038c00250658e9e4192010c22b0041231e2cf88c6896f166425b4d0780f2341a8dac18303ea04f2630c71123693096630866c8c7f07d431f43a38746309202fc22b00bd32ce3a58cb2a2ef14848bb414981c20522902c661240948f607494568513084c14441c1a53a07027aac2131ea948de3889024a46719e4aae4c01aafa3002912c1631c81248e1f483e71245390e72194489ebb51e47ae521184c6167cb4c81111c2d21be22f886e86d31c64188430d861a0da2906c567222947a60978bfd24f944563a79114833b09a40ce48cf8a6614ec5f888cf0b9237d447a4ecb8a823f8a5aec22b226108be118822f0e7d2c760df8b1d0b221b147654b1d837e164a0ddc3b900560054600898905b606ec06b4ad195a22c72594cb5d078e2ca28f3d26d071947961dd898f2c31171612b85c488e311c42e75003a0060c428efc0f30629234e46986bb0aa146a676e91dd0e75462e22b861aa2fb19b4338868d098545be22c91bb061e308289bcbf504d60ef42145113809e014c10450cd934208223b3c767223123de213860b11ee1842864c1152b5d424607f8362881b030406a853c8807100c206506ba60641ac29e45c58b8a183282bc0c3237d41561579651270541363888b348ca311ec8c48650a0972a5411c823f14d540261159112a007542418a4fffabca18727f6c5a717d509ce06180d304e53f8e09792429fbf165c38e4fcf802a029a7d9cce5014e385a7d8c0bf2b4d3e8692a88b09f33175411685929eff389c0b28ca49eef477c1804f758466035a7b6c54727c93da633c8fe28553165c1544f6586e249bc8924f5f8cea3dca7a3c5c1097e16324d7c5ad135d3c9619084689ddf306c92649af935e218c35186972ad93b862a0812f28f53b7e088813a91b7168446d4ec985c20ec22b1c3d92d4206842b14eb18a864cac1b94e958b3a1842729c4c10cd538de05085a10409118e0a584629c6316a44574941829616dc4a04e2d839e220a710c1a11c41388e3a7826305b1388644f90e91105384e344868b01ad336611d8cd89c2314a47134e098182400a6ebc0c301a609b262cc1b117e9103e3a4840f18b1351e6eb8e090992131c6a34e099eea13446a44dd79a963e142668f76989b384c70082c31899374e98b8bf09b8b1cf419b842880b301641034dbf8fca385a6d4d26f224d189e36e862698d31b7c63495169b3f0f04050964690d30f044344c99acee3262034c5c300d1362607a80a8802300446c44d83802252e26bcc0111f31344e0088d129a9b0044708433980220ce2643c0111ffd31a6008916e98bb00448484c598022504261fc011282d30e600892ec986700449f54c2b802241320f5c01103d53096008920c9847) (ReplayFast.packedGroup 6 0xd476182f31b6d12e68148c98889311b425c8448a78f19f487553a589724d32886c3bf04b64432826c70d20993e867d09118a4ff1c3493f4481809e1202828ce130c9914be25d90510a5e45329b1ce130cd93ce616f835e9dab12e422992b8993f3ce476a82c3193d4d6e16f8868a683406c3358671012e35e2914d2290cd54cae25c802ea40f02841e085a124aa21a445e8c05040a0b7416f920702220d9c9ad93a509ed4c16966841587761052966c5a107761c740dc94bc86bf166c798835e8a6f14dc84d446f896a11bc335524d836a04d4101522d8b4208ac119820509ce1642237c4b50a2a4ae2236c46f08d948466119410a3670444ad74c5998b24f5a8b9c48f092a319a89bc0fd2135443609b9606a1f719b433582e52a4d10562d084bb18ee3d5c58e84149abb0dcc8d983989a53225c43088950ec2223c40e92930d6133a687d89a493db59dc0ab836d1339185e4f686170fc9248e69486331ab919be8158cbb1935027e1dc82e119a6027c04c8f6b00fe263c6008ce912464e4c25a866e87e70b841f950fb85ce3002238c68708e1434e3a783b71fc1433625d8510a1430b844d99423257a2652345c2e124ce1a2c1f9504ba95653da824c56f1ff1411615b90449f9f1c3443f4fb3897e19aa7c1c7472d61236e1e088da8b8b1d3c2e249af8daa26ba710c7111c413d1e36a91729e8702ec89b4f0daaee43326cfc5a11b3d18fe12d863e8ca3124c3284c1f87ee412a230c3a508c108de32d823686bf307c1af4edb81aa4fba743c12f281137de36a92cc9b7f07349e343a381020e8a66bc20d19ad369e1f293929b075434a674c7185c23914a2c48658d0e219262fd3410b3e3d1c9b14c5985c2144463892670a363162622c67b24cd30fe1a9830086df0dbca894c1f810202142c847e7878a1f9c1cb47c38f86510a5a0c3c11c792bae33a8aea965b1a847a14ae581c2434a569c6770cea2b4a565c6751715252e2a0894a953b1884249861c8c2f3f3c30b49ed84c6167c1df8fb2931351a47bd49619b4e37041618c448c2f098c2cf92111b7d155e0658f08880b05542cf83bb03724e7460e94b11312360c62f8c3e83831b9cab2865f0da21ba444788330fd2101437381c10aae185c1e08621184a0b74168844b059a4c5c9828961212e0e7478483970246067c1e28a9d0e9227b254ec6d1245a493433a8ba3284255fa4b0c88f10662a744b08b2528422c8a54ecb4128422cba4f6c9ed049e4e4c06b8df70cd527b61e081ff060a10a230bc59f13d9101631081c10aae18747c1865f0da20f0471e86e9111e1f542cd86e72aca124c54e84052a86333a202c4930b36123c95b8c79083a101430b4a9d8842107c64849eda71e55922abc6e70c3a3e0c2ab83892ab1155e4f686e703822cb4310844b0cbe2b941df844b0da2166c71e87490dd2223c3ea87e91066558c54e844b15c62b2c57585570246220c0cf95ba953b1b44374888f0faa558c4b08ae7153927b637381c1165a1884225861d1f06197c5728c1f13d92b9636886e91db6223c4198e8712c22b945714e879e1a2bc260fc3bb0b364e740dc94b11312100c202849319212cb60aa89ec953b520c58549ed871218747c1955892c322543b0888f103a5572469c12f271a425a375c2690c1d0a3e097932b2d650706375865f0c42187423c848f0cc6122c22d844b1f0655b40e083bd220e43ec168828f0da21ba44478833221a234c60f428f8c42441c32f86d10dd222343ef888f10661fa43ea844b0cea425c54e86d116462e2c5c68a9b073a0a9c0e78383170e41242ad8f1283831b4432f86e9111e1f544f686eb0cbe1b44374888f10661f54310844b2ada4434a4188d30e1e188430e848f0916115422d95252142307c1db828f07c20702375c65f0da21ba444787d50c42116c225956d12c20ef488390fb1fbe0b447438b2d2d6619d437488910dd63d7cabe4b2d8cea1ba444886eb1ebe2cb2743c88f10661fa43ea958117122c8ca728a9a92c3197c36886e9111e1f5430e8621091e122cab689ed0da21ba444787d50dd6520c38787112b062584b59958b0b2e483474389f6ab17558c53e5583a14254942cb85c3251d5496ab18aee93db549433b867513d92a7682196b315395606b599421153d55fe5c88f0916454fde33a93f6a54f198c30f4edb8da24a9a573c6750cee2b9a653cedb194e0b0c79f425384a60994aa8557d8e222a1aabcc4bb18ee1664288914d0a42034c46f526187720b84612423d897631dc27082df005e0ce471a9261023a08f2ab9c71b0631441e883805119a5559630e95650c4155c611680d6851f0dac147556d8c3a18843739565aabe124c1c48f832c9d557e310848f0c39557626b878519a1394e7098e52851f18747c1828e9fbf1d3c7ef555ba3b219aaaacc61d0c42124c1b08c909de3165c2c74ead85823bc260fc7111d5a307aaa8d3172725403e8d2903b06293a2620692069af73a24a2686108097012c8078d7aaa9314542898740aa5b4e4c3a0551d86b25472a93c4b501ad4e4e347868d01ad192e32d8be88087217443b8042861b013c18644718dc64e4c39e864b046611c2a92c6770cea2b8a349c74907c61a4aa8ec35315bd542e1ce92352a0f0b44a82c4a90ce153e615b837ea9571b8c34394ab22c553de3a486e30d0e458c033873d0a32))) (q (ReplayFast.packedGroup 6 0x1d84ac146b397ca1acc5ec4e459c8a0b645c08fdd07a22fba7eec415169a3d5e1dd92769c8b3f745f28e45082a2d343868f5717dd3f763878e45882a2d3416c8b811b220b3458644159c8a10541e082d917020f1c38885b3174e19d491b8291276d29c6388867523fa459c38a90e9046a29c220acac3082a2f12784c3c50e7e1cf42d2867b20fe0fe435648d78e2e0f0404a90a7269d16ce2d9812306e61f4c3ea90e90fee235c1cb45b38b4202841e08c05040e08d42d94e45961a31c633b94fe984b4ea43924a718fba357220ac12f2d661f6c41c909517b10b6616c8c2487470ef44d982e124ce14447228f6b0d860ec495e851b181a3fec1d142d994e20b645a6841513d637444d982e11ed6263a612cc25158631c45d386752b693a1e1de82e124ce1444722949d0a364e2c7fd900298e3309453882d9169a10541de870d17de1d246384c25882a0b641668b4c94e30b645a6841507ba0f842b1c2e11c150b6616c8ac3082a0ef42b1874914e219d45d3907717ca2f140d094a11d0e0e7414882d1184a1882538c2d915861c44ada45638e222fbc36b83d90ac620967ee87150cf61fc4937866c8ac72fbc16c8ac3082a0ef433a8ba72af22f942b1820117d10b6620a8711077a3c245f7874929a249dc5a08ba7178a2fa45f2933d14e2096c41283c505b20d1433a8529246e55f49504825882a3c245f78749178a0ef493b8be916822f9499e8a7104b653445d387110cea49ec294871520f2208c3f8812307320e5c0cf82d103fe021ca8288249e132f1420a8f0917ca0ef47ef871f07b21b5c8868ba70cea4d2c457510d8976591463b8edb22d13c261ec910d17d25a8445887e9108e3c24a8394a6a21b58ec20a4e318dae0f64718505d82524d4c11d905c987f19dc61f4415978a10545618b0d00ca2f6261fd563052a1f643e68c3e882b05545868415174e19e48869562ab7716a4a53878521d544363ee905b0e2a3dcc3868be50b2a2fba20acb0d0cee53445f483bf13d62fbc38686d72b7621fc44f8b4d10823f6420a8be52d4216a41e290eb0cf650c4674910d14e256dc5ec55bb9e8e2f62adcc2d12a0a15e2adad27d178954fe386953ea2db0e148b652df81c642e2717cf9725be38baad9d3171c25436e14a8ae898d31594634501d8b5a436c88c4ec3949614a45374da18b122772613cc271d863682628d01d18a156c62b785ccab5b097c06b55a7a45216326fecc551bfa592a32ac66d0cd63fe432a5271a4e24962a68c3bf0e923fba930c44b0959474e11989588e131b8438450cf8cee5732850d1d306e51a2e6e883b905c2499c2888f6b1802263c86790a10d153a863708ea0a20f0b34170862124c2138488348738dae0dfca688872ab4b0f44afb559f86a20a54a9d53cf8e8a4bd61f083b723914afe1dc91c8a11704b49e7908aa3930b34638504f8cb60d4c153904f2ac5408e1df94ae9f8b19d48754f5984724bd2776c3592a7539062ad8e409dd707cc1e14cef8ffe1f743f892be99730a6c14c802e99633f140374c958b5a4722642ccef06f234822ffcc950bfe32e415f8c848bff0b242ff4c959eb232541608eec99271b1c811811d13a5320e6588c8305920b047754c8399260afc641559781d614b41258675069e3fda654c06100fa140c86a4c1f886211425bdc74d05b12a560af8a95183e08ec5bd4ca382b6056405f91f88ca319449b44c5b994632a42b88c5aab1f0a9c5f24c5987721d241f08c5918e14c4e98980cb1fc952860d094a11d0e12a41ce934185a219c27b2c3591ec93d5e3a392f0963b0eec2cd84bb1eae2c742f99340ab1719c476d92e68cff04bc386867eab073f44abe8fcaa9ff0a5491b54a1825e06841ba94a124694a162d68541223243f445888b710662184ae890949fab19d4a7f4c31859a0fce1dc90cd24ce0b846e88f6b1802263c1a1928518620fcc7ea89c4ab030a4491b557f8cee3f94a3c957d85224cfa7fec4d11ffa0a82ab6c4fb098e229a1d3c3a7258100363c788090ab614240068f169d2700dc03790a301c63a4aab2d5b12045550e1a983591419483e112822729cd46a690791a8a593156c65e5121a5920cd48904ef185ba0c5a462c5f1118a3bc2936c35924d9459606a9164997f0824aa18206992f4504068911e81cb32fc0728c89057e325aaaeccbb28a60c4aa9ed5130985462e19a906c99434b5453c906c98cb016c0308ca085a71c6438b82d3040e088463251698a2a1a527c6c6a71f1944ae77d85091e053b0653d867d18593ade40f912b06293a8633087049d3b3a7475b8ec10d423a826fec66318aa11b4192cedd0cd509fe13f83251bf9367e01580a122d2367a342d18b0d0a54f2aacd66b2ca241b2187c71b061e13d2a04d409084d54f6b48802f05361872a39c2990c41477e8ef9002a10716a48419336a58b1c3496294730d3254f2931c59929d142068409262aa8708848a05081a1024cdaa93cdd1047954963a28ff4aa1b1c3c2d388e28d67169c35952d38b0a173a43acaf515fa3b8453f46b38a861c3ca9890dd007e112c96946a9a6461aa435c86b310e94c4e33b93132b9953de2d6896f8bba25bc9ef54e58a2e30e2a67c67713e952f618484f4a9071304914835ea0bb41740ee5443978a04bc56148a5833e2292a08caf5025e29faa04c80d08494fbe6688b529d87) (q (ReplayFast.packedGroup 6 0x20a486888150cd23bf421c84c90eb63874255855b1caa15bc70283a903952fa65f78eff01b214b42648ac38cd23bf2429c2130d0219ec5f78eff09fe03640618c0b152a20ac429852d098a132426984d11dfa3be49d986690ade0c9c2dd96250b712a560358235017e2a52340cbef1dfe13fc06c86811dfa10e4264923a8d033c1c7128ee901f603fc030868117d12a563b68ac28d03389477480ff1d1e084c07d8c8117de3bfc27f80d901861a043418ffd1df22a5441588530a5a16ec26290298ade4eca54ac0bf21a21db49ac89c11c0a057c54a4be99d1e01dc5f78eff017e0a243b48be89c4b2fbc3508efe8013008477d8f0300123892726c6a11e0d389677e80f119022fbc77f8e4d1c4a3be2726d56d105220546d84e258ce203d40788c9106121864b2548558d423892059c6691e0d00260798e8f042603d4774806117de3bfc27f80d901661a9c3508f051e0e19a4772831d22c200248688854801303d4774806101b2002421887811df2437c81f485597de3bfc07a8ee90d423c1c27f80d90a5a13140798e8f042603c464080c3017e1194449855b0c4a3814334938b1dca1c7c7a988550b7615bc72684c2816703cc74780f1190201845f78eff09fe036441392a101ea40a2010cf0325ee008477e80b31a4203d48b98ee881673c0c97b80211dfa02cc64080fb20533ba4191831d1c4b389478340b380423bf405980d922e63ba407f8e8f205236ac0b381d522cf476c4e0502997de3bfc27f80d913d61dc4417916693d701ac05f9029138100865f78eff09fe02fc946882b10521db440a877500423ba407a80ff01f634847478c81099250544f589c0a053057c81490e680432fbc77f8321063a3bdc772931f1a42008477c847922fe11ee23d8c80804350f48e8856f0ae207340108e54a63f0d14078852b17de3bfc23c8db11df14a365f78eff01b214b426484c71a423be407a928d1dd14bde5f78eff1e062f9469080f101ea03cc6408ee925ee1a9c8b98f051dfa11e4ab68ef8a5ef320402d8e8f17de3bfc27f80d9104e4a868c38c7b02be439c8f6d6771ca9461e02d882b104e1db4144800300dd45ce5f78eff0d421a9c78396611e092f965f78eff1e0613fc06c807717ca381402e821d102645ca5f2c07717de3bfc78184ff01b2030c06080bb23da3a3c07c918719023ba402d92a118f611a472a8be51ded4a3635384791e092f9608b8c8100623ba45f78eff01b245fc97b89c10ed61dd49468be4a5ef057cb3b52a197de3bfc06c88270a5a45fc946c4d124df11e477c5255990200c402d8ee900ee2fbc77f84ff01b203042648ae50a5a0bac177882719223b9463d846925ce39541d48ef6a3db01dc5f78eff1e0613fc8f6828900b632040388ca2a3db2fbc77f80d922e7209c8b3c52d09a23be48a4c4771e01443602e8e04a14f36ac79c8efca0ff05ec702503f8cd23b9430c92bb1d893ce60e681d11caa044481f4e3785de38963348ee49b3f084c1088f0326ce3bda633c15f21ce059c8a48daa983b11f47804bef81fa32040818ee91e020b2424a8f0497d332047478ac39382057c5614be58122023c17781cd25ee3b924f5c15f13d6439a5e2c61922fd2e9e72a8b81a56e38125a6d4151b552c367478c811587439c54ac16713d740a46d548db8e8a1b7ca8b91ed0e7922f63a293aa8e571b6c1e8867d27b11b2e10382d129b914360dc82e10a191ab61e385b28d0b1b543658afc8c0b0f0418c831101363ce2279c3fb2bbe1ab226bc3572a7512b625684e105be4a3422e833886071b84381413f952a4c7a09ac9591af2389202cc3c100b2301471b8111027d016626b85a107821c7402c813f28d204d416b872b0cd904d602c813f09ae04d434292e306060e1c22c861b298a45cca2793fa827f04fc6e8931719724d6c017413f88ae4e9202cc4f3059a01646cf813e80b30f042d080a1040e088498b84f31ba21c7416684d728561d4411e8059258200a408f86c70dc61caca0182b1270612d44d082d3228215b41c593fa89e74c5c2d083c10e3a135c05092770c0a0b5c27982dd12091a1626b9254827f135c015801908ae561c13a80d1027e236a26bc5a1206202841e0871d262e1a1430e84d7298a5a34905825f049e4dfc16e80d7096a13cc8b4866a8d0b374498b83c10d0a301471b8111117a21a431082df279522f698b8619274a32e2342c5a12416097c12788bd26fe186416e934d1822319a26bc25b0d091056b5987d320ce43a4a8542d985b22e0420a8b4d09ae2b0c5868bc513d641fc5f449eb961a135c20a8b4d0772510c4f591bb183a2e9c5f2867512b927ae5868415169a27ac5f786750d162e9a5f7cbef0e1a135ca218ac30d662f1283fd4432d6652943ed83450f5e4f5c04394b49fbb59ec8014b0d89ae2b0c5868bc52886178c722c6770d67521ca5f91548bc71aec997450d8a1a51aa26bc2d91c8a2fa420a8b4d17020b34586867706ae178c338866d095219ec3598ba70a521ab443b87d5103a135c5ecc44b2ad11ace2f1866d0cf610545a682cd161a39141dd82d917024c149d58f6b17ca1d44387872f2616300429194848bc72f141688415169a0b3458686771c8a2fa42f18ba7260a1aca2f1c415169a0b34586867705b22e047228be90a522f643ec87fb110a449c387823517ca178c1b94bd98f9a) (ReplayFast.packedGroup 6 0x749ca8a8d0a0e38144c28e54803b2fbc77f80f11a42017c77c91d10ef21ee407d8ee9049200240a48e8f09561b0c06c80bf1dee108c1fc80711522091400e814b1c09092602f8ef902923a3c5f78eff049239542c380fb01e23ba4690803d09a2426c3508f0718a23bdc21183f90642255c45584fd10a73c043e3c4851df5161e1248e55039a017c77c800902923a3c2558bef1dfe036464082f31d2600dc90087690ede278c690879d0f7203d41238ee90bb20fe48198ef70ade4e540d4810d1c0909260e6805f1df200240a48e8f09561b0c3628bef1dfe0364060824919020bcc02d8e9324021db469080f50b0e025404b8ee91c2a4e8c7728efd09f64582124c1cd00be3be400481491d1e12ac3618bef1dfe036405f80fb01e23ba4690803d09a247442d787790f721a847838c511dee0fe41908249048a057c293801d221a401202fc05f0f83320431dc4911e0112ae108820f1dee0bf69ca8e0480bf017c780419183aa0642082c77f1ca9017e0a48e8f09563814107806b05e6016c0048bef1dfe036423b8efb09fa041407a8ee90c761db48b08ee5051a017c03e80791dfa395408e81ac80bf002403581491d1e11dc77d810501ea3ba402d84ab1c0a083c5f78eff09fa0364179863b0eda4584772828d0d8a02fc3e08ef706823c1c1d29177023a0bf402f463b80d618ea3e0c06b02923a3c23b8efb020a03d47748bef1dfe13f4179805b247a1da431dcc910c321612255c009017e04640ae42f38292002436180bf02be007487341498186052477c82f302be3c048c985f10ada123c82342f382923be405d80c30182259477480bf1226348407c8c8100121b0c3628bef1dfe27043b487c1095613142648efd087e368472a82f31146074c6d5811300aa00bc62e828d1d8a4aec77242f38012030405d82eb05e60bbc7628ee5050e015c4c782e8829302ec06180c112ca3ba405f89131a4203e464080090d861b145f78eff01b213443e38e550292480489781d305e636ac762811318ba10bc7e341498f8e395405f80c10186244c6908bef1dfe03e464080bb12ca3ba400486c30d8a057c00e8e051e02058c10a85f11b561a8481981131e0e215c77b832102920bac17982ef1d8a3b941438c5d20724e74174414997de3bfc02d86a11e0e002436180bf02be0074702803102924f0c77d8efd18aa18ec8bf47c7817e030406189131a422fbc77f84d10176259477480f9190216bc44587731e0220042f89033143e19162b786448b5f002436186c501820bac17785ae8c8b50f477e45af9c2a3b922c2cc811382348407a852a895744bc1798ec50c3216ba0d5c4fb1df9064679c8daa80130024780402199ba3952004c00901f63ba45f78eff0d4e126c78240098c8a34840108efb0012030c06080bb1902041474789651dd206442d78c9109563a3c0188431035627040af85850f8b1ddc3c0c80708a1161605d80c30182259477485f100620364445808f05d60bbc0e68ee504e24b9c7d69192835700c479441918012191405d80c30182008477d81051d1e259477484c50c8a34845f78eff0012132477e93c101821a9c3508f051e0e19a49a886c70e660642082cd21190200c45f78eff09fa03646058235152a04142c287770f421edc40b882b068a27043b480cf1df206ac2968e1b098a1324340ce551c1a3bf20d5c07717de3bfc27e806101b21764819856f0d0213242698efd0b1239540e8820d048a06ac40983c91f691a0606c80bf282a023c62390a6819f27043b588050ed2202401884d1244e32dca0a80cf0cee4782322c021001203c407a80f319023ba42c285871df2324416486191e09161e0798e8f01ea3ba40788c8117de3bfc77d84fd00c2036401b8ec700de18943b4876d10021a8478391d91dee0844a1f8db115863b922c2ce8f18ce3202010cbef1dfe120c78280211a4203d40a6c6a71dd10086061800909063c1423b8ef917de3bfc26886811dd203fc07d8e8f1902161434e8f07004257a43998ffa80433be45f78eff09a2021c782800901b202fc32280211dfa13c427d852d0bb23ec481990470ade161c32f8e5517324e8466b814d1c091616747882b10521db43ba89eb169900862c293c1201640ca004cbef1dfe3c0c00485db1d1e3c0407f8ee900423bec340c4830b5f2fbc77f86a71e0900865f78eff1e0614a40108efd017e03040618bef1dfe176c74789131a4203fc77485af05de21522d7c0bf0182030c5f78eff0bb63a3c4898d2101f23204018805b01fe3ba427f80d911161ddc868917f19220d3480285af196e12ae30c8ef880432fbc77f85db1d1e03fc77480bf0182030c4898d2101f2320427f843909920d4c65587770ee64344400875b0b4e12aa004cbef1dfe3c0c0108efb001234844298e8f01f203fc6408ee900621a0477e9255068e2b92340c0f9190203fc774868117de3bfc27f80d90f0214b441487751c6e222a3c0c0ff1dd203e4640807700c22fbc77f84ff01b202fc26886691df23b9418e8bc50f8a437c3e3876d0f024e9c4e082191c0a057cb3a8e54978b4aec5e28ec497d305b470248538d0201dc0308bef1dfe13fc06c821310a60a2486a8781104e2a5486f852d1902132426880fb1dfa3be477486a7207e3c12429c68117de3bfc27f8853190203ec7748321063a3bdc7728be91056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c8cd421fa3363812089c1130a550506000815f00be3be42de8ee90d4e3c14089c61919210246b3b8e0480bf3484268844b0a460024747805f0122050406391f10226447a0a0c0091d1e0074640805b09a2057c8f8814105d6489c3be882f114e176464b84210832087c40682231c0a3c040b18dab236a1c7210fc0091d1e106421082eb244e1dcc77b801d049e2fd410f832f1e0e1c7444d89bd0a3607946d58f031dfa463c72a421f9dee038403b815f043d05060af80091d1e47c477b801d1902016c0708077000205040e691d10ee60d8c18d821f9026086c0a4c21723da38120a0c15f00123a3c8f88ef7003a320402d84d101c201dc00081411052209c40a83630636204c234821b042e3c0c6d88e051caa18dc77e4141914e17648ad41139dee02040418085191e395477284f1072a24fa048c05f190234847748113100e017c0488d20822713443bb881711161a841778f071dca19a49f98efc81233ba464084d1007a45fc60f8efb09063c0202fcd2100be004c00a804901223c1474d811310a504e62428f008227134401e80091d1e117c21890af08a23c047678803137a20247818cb70ab6024e1568e048123126c780405f82be008200ec50109fe3c1c4de8f028013057c000800919020074702816121c636aa010c001217d00760af9677001232040af8001003a0084780403b800200868fc84911df239546d581cf228e3c0c24b84851dfe44ac07585db02ae4694690401d801232040008072801301ac11a81671b5642cc8734001817e02440008d2101e205040008d2101e2320407a8ee9003a3c0c0488e8f17de3bfc06c80211dca00241848c908043084c2ed84ff1ea61ee4a0d4009800234840788c8100b603d4774801d1e060244747821317de3bfc2ed84ff00121b0c36280d901820a341748e15074a395477b807907f236d2000c01d1e060244747821317de3bfc2ed84ff01b201dc089852d1052209c41687750f7200847aa8247011e057c000803b00620a247628c8120763ba41a48092804304e46d580911d1e017c05f81cd03a20082089cbef1dfe13440898ef882732fbc77f801d1e06024474785db09fe036401c81d502ae3be4089960f011d044e02f8bef1dfe030c26284c927663bf2048c01d1e06002406180bf0182244c07f8d211dd2044c6d581390f42024417582ef0b5e3b9472a8219051a0ba40e9810b2371024609c8777017e030406189131a4203e4640803100be2fbc77f80d9244e32ac0488ef91dfa13149d94139822636ac05f80c10186244c69080f9190200243b689c102c638141248f00822702fc06080c31226348407c8c81006203fc00486c30d8a2fbc77f80bb022604e40a4828718ba10bc295829d0c320bac77c84d10f8a489a0a4c0f901fe324209cc0ff01f2091202fc56f00be04e472a81491a4207440e98e8f1b5603e407f821f048b014c648421f801215bc02f81391caa052469081d31b56044c8e04149801215bc09c8e5500be07340798e8f039e36ac08992468273017c0e68bef1dfe007478184ff001202fc08e8a8d03863bdc1d5821f1dca04e469080f101ea03cc6408ee91d1e3d4c2ed83f90f723eec0a0c15f161904e6004805f039a2a3477b811d017e070c1d58ee5003a3c0c10f8bef1dfe13fc06c81391dd203fc07d8e8f1902016c54a943e8273002402f81cd023a02fc0e183ab1dca2a3477b8327003a3c0c10f8bef1dfe03641a282ef0292320407c8e8f0bb605041fc81d5049636ac0af8047027105265f78eff003a3c0c27f80090d861b1406c806b00b600c49e1900519223bf42688c931df1017e5f78eff003a3c0c27f800901b2017c690807702923a3c07c80ff19023ba402d80311e0209141248e0505fa386472a85af05e6023477b8f250ee50bf6018805b00ee1e8c3bc80b9068e0232179c0ff1dd203e46408009151a16bc0ef88a302c636aa124c1190559091600e8f03043208745d3414980be34845f78eff003a3c0c27f800901b208d42ed821302923bdc9ca8e0502ae3be412285b910b21eec123863b21cd091600e8f030ab606468a48efa82af1344b0791d082930074781821317de3bfc2ed823500be348400480d9017e05041238f5502be0fe477480fb21ce04640ab4141803a3c0c1098bef1dfe176c03b84ff01b21ecc3dd8851105e16ec296872109923c1c77e8669064e2f9440980611df5017e5f78eff003a3c0c27f800901b203c407a80f319023ba4747805b0bb6017c9ca8ef708460fe41908f550f6611a463d896b1caa183cb3b405f97de3bfc00e8f0301e63a3c2ed80f11902036470290e71f3e1edc3d9876d001a3a4c2c2926f1df500760048bef1dfe03640a48e8f0956017c77c801d19020bcc74980370ed21dac3b7879d0eea1ee40c88e55028247444f182471a42176407a90331dd215bc1fc81a91dee043417e4141828234840a48e8f032239540e78dab0012044c12492468323017c77c8bef029200741798c811d261da4400824900123bfc05f811d038a51c4322414180be3be45f78149003a0bcc6408e930ed220041248e8f00123bfc05f81d10322395477e811d038a15bca1e401d84920524747800901e2348400e81d103aa39546d5811d008e050200ec05f1df22fbc77f80f11a4203ec77482490012052474784ab23a21dcc3ce86a11e0e) (ReplayFast.packedGroup 6 0x1cc64092011dfe1804747821322cd02de3db805f8eda2702001c0090006033c77c805f016e073406f84c509c6348401e826d0277270406d91fe81bf000c10f805e816f017c0018001016e138c66d40b7816e32040f98002816f3484001805f0a1e02dc004800300be143c000853d098a44bc1759170816f348400489c10ed61dd40008ec50a7a131489780df05d60bc4774915d12d9017e001800100be043c0398f01092a05c40a480b7027505260678ef90002017c0398c81006e3bf400481cd029234844e080db099a47fa0a4c05f1e023bf4001847d1df6140c24a8f05000201cc64080cf1df200240f88e8f01c6196c763405f8006017c24a8f0080bf381477e805f1e0102de0298e3e80bf000c004849708fa320477d814900be1d6c690880f0a5638fc3ca80b721c10526001847d1df6140c24b8c811e0a01f40678ef90ab63c0c2898149039a05f474781832322411c2b6417d8a2600dc77d931700ba002400080e3041e37648a88ec70ed23b3c3ce881326ce0c6c77b80d7079208b49658e548293000c289847d1df6140c0678ef9092e10cc000810d0ed2200413e853c821b320400489c10a5638fc8708d20819f000c05cc4891e0102de0f381488007000c780408f81d6002401889c10ed61dbc3ba87b9011e4b4470d84c50d01001610980eb001220ac41691870eda1ee44e08e391f7634841a58ec521c23ba2001ceff0012000c0c1818702e23a3c6408e05000a3bec23b84831df23c148518769100202e478180cf1caa02dc0a640b98012428c3b8882f0ede1ee407585db09fe3e7c45381cd0171033e28e8a1f045a507477e40b78012428c3b588050ed21e3c98b80371df6083c02d80eb181601e408681510dba02dc14488130a0213ec7838efd2432110c067875504f200bc02981371d8a02e4a1a40cf886a10dc42140b78012428c3b8882f0ede1ee401b820f0002302c18d80b7019e3bdcacb85db1e0614747ba40cf80020f3c1938dd9039a074469083052aad001600181831d1e05c4702820f030e320402d8eff01d613f4002855b0ab23c0c067848f262e05f472a8079000e1ddc3d090d504de3ba41228d210062074404784d31c324b4401f426f80020d041908f0711fe3bda122c003030e320402d81831d1e05c4702820f1dfe03ac002855b1e06033c247817d1caa01e427e800721aa0c6c1a340079e0a117c640800921a21db44e0806f1a42001c2958e3f11263b3c19b911082fb3c146408009143e08b477e817d0eda2704690852b1c7e079c870417da62e0004654831b01ae148412440cf800605c470281831d1e3bfc0c38c81000a156c78184fd08be03ac004800118163be42508037214610c476386570ed61db43ba80cf1a42091472a81e702fa287c2778cda848b00142ac855d041e016c0758079021a1d5430a88810f161f84b40837e80073bfc00082f3048a000c09e40b9800213142688cdb1a41000e00480031df201ac74781cd240234840f38e5500f2083413740039d1e0d24001913f1c09000e23b8efb09fa12446328c81091e03ac004820f000a156c2b68f03208e0d3c3b789c100de3484001852b1c7e02e418d9110869f17342b7820f039a1e8c70c91b31ca90d2623b8efb09fa12446328c81091e015474780eb000204ec76f8107022a043c72a8deb1c0a01e4002855b0ada3c0c82385cd0ade0d243d181a903a234846f884e71c690d2664080090ede02e418d89c11a4214ac1a3d1111c7d0bce77f800900020bcc77c8055092211dc6408efb068e465409d900d1e06041c702855b11763c5a1a3ceff1902039c77d8009039a07c40ef8d211caa00c44e087690ed61e743ba808f25a2131477e95af227e041c7028215001a06a47018f0285e70bcc0bf8c8085e704f400481cd03e20bca17ec8011b610bce9008d2084df03ac00480011902016c01b90a313c61da43b783f70f72091c293881306360d3c1b38ee8848b438c640421f8002143c29e41638a2614f20a4c1511ca9017e85d89c080133c0410f8d21048a320406d805b00ee017c77f80091d1e057c0008601029209bc8ca820b044a088c7818ef71c0a125423e84891e0a3bec8958ef90ab610c423290d121aa0c841938ee9095e347a0a4c05f1dfe122477c847d1df610c424a8f05262e00247478601043e34841228c8101b601dc0af800122fe3ba468f8c9723e20bcc257824f1dee3954193814f03be3c1c6d5875d02c60522179d3171df6087c69082451902036c03b805f1dfe0024747815f192e47c41278ef7029e085c7838ecf065e142a143c17f1d1d087e02f8eff043e09b60f98c80848b017c77f81f3892e3c020a0c6011e01044e905811280bf017c0af91a500be002474781f3028236aa0f9c15f00123a3c0f98c80843f0024747815f028236ac0f9c163043d05060af919680bf34840048e8f03e6088472a805f048a381464081631b5604341128ef70282031400e805d01c2057c09e81cd049e42f400f8ee480bf017c77c815f000216f20f9cf0100be3be40a082451c0a0024747815f0002124464081631b560a1c136914103e607d490b428782be0024747805f1df205041228e05092232040b18dab23e20154143892b02850a1e0a080091d1e10841228e050002057c02f8ef9092232040b18dab23e2226c13742498d3a3c1a122c0091d1e)) (q (ReplayFast.packedGroup 6 0x15bc42885bb0e3e00840c38efa80433bfc0058ef91e02008405b822b037e33b477b405d80163be478080090f6e1db48518c810f8e1ecc004800b1df21edc3b690a319024344781801d1d1e3c040018cb701220504006803b8076381202dc01d1d1e3c0423e80e8803b3c04000805d1a42007428784e302a100760058ef9010a00240008eff01c2320402d80e721461da40498efb0a2e007406b8c231a2608947818e551dee13fc63d808f865e02cc193401d801202147808eff01c2024c77d85170906023c702800b1df23204851876d01a23bfc64080e700b6000406f8ef70436043400e896d287e3b92086cf05029a3bfa06fcf051dfe0d0c12440939e02037c27e8f01012600240058ef901c2320485187690f1e1db4073805b00023c5c78185f1143e308c72a831b00f2085486a4093800636ac08381090125038602e8d211e0206348d2405d80063c040058dab00ba39540e98027092e320477c8041001204ec262817080bb002c77c8f01000636ac00481571c0a042408d8f0300ba307477d912b0355017678081571c0a046c781821d000636ac084805d00ee002c77c800900023bfc01380e1039a06b427f8efb0a2e344c24284830636431c08641ad89fa06ae78b855b0f2e20448f1400b9e02000c6d580090016348423b8efb01723bfc01380e103aa074c7478e5509223204658876902ae3814006811b1e05055e08b82ac8017014400084e7014a055c9da859b0015055e780848f09123bfc782851b0491002e780848f0002139c9879691035a00240018dab0c76320401984891dfe039c037876900a202949da8f31036e002a099ce4d1dd1002e0e68e55010a000c0008ccf18460b74772800b1dee23fc33641058bea14f2026c51d08863fe42628085000636ac00091dd009a043c116822704661ed43d987bb1caa3a3c77b8775105e073c0ab800b1dfe3b94334852d0a023c1a026c0d70b9e175c9b189591be900c60018dab044608a40828e8e804f000c6d5802702123814085804c804f3c0477f80031b5600e400481f31902009c77e84c90275009e0f98c8103e23bfc07080031b5600e4043800908ee3bec658813b0ed21dac3c7879d0f1a04cc0138e8f0a5200c47818f1701bf3814047c177233500c6001800901c2021c23b8efb19621dc441784fd087e02142f88031143e037a013ceff0012000c6d580390276134c0f8844b0356023c78185d9143e54c40138e5483e712440f8ceff1df200249008c81000636ac01c8f010f8e47443bb880709a2307a06fc56f01be39520d5c0031b5607542ed808e81bf000c6d581d302161da43b5879d0eea037c0d44171800636ac72a81d3190200240008ef924023bfc780850f02a3180429e40df800636ac0e980010432085c7818ef70a3225ec48e80de81d303a424b8c8081d303a477d80031b56002407181510ed21dbc3dc8171039a0754690862f0b123c0c0c3c00d170105c628780010a7a00242ec85ed048e084c781415181c6000c6d58033001201ba074c0031b56002424b8c810066038c3ac8efb092e320407180031b5600cc72a820d039e148c2548009048e1224037877f1df21da43b694df10121e3c074815123c63814118912a82af000c6d584c509c6505469040e98002304428780031b561e848cf80e91dd225b419a90c481d308340008c1102ae002407493911ded055e004833706863ba40748ef6829315bc26f40e981d245e2048c55b012205062ad907f1e0100868a48020821f000c6d580090462089c1168e051d1e39540e78f9e8043176477f80031b56002477c8f01021e082c2428c812146039c3b787b90906008427f8f030be208b47478e55039e091a010cf0500123bfc64090a30ee220bc2ec80db1dfa229c35384c51dd200847fc410f9e023be42ec8eff016e121464040b78012000406d8efd010a315424180b71e09036e85191592ad9033e28e8c550b12120c64d85d6816f1a747098f06809b4adc72a40318a3227749da84c51a42038429640218b8a44a2001cf01000600842b3813c8043000c2ec8009039a00c4690804d03e2079c7478e55041a02dc77c80cf1dfe03ac12387b70eda428c6408f01030e0082067c0311a4207ec0a040b7806234840fd8003021e00c469081f11d1e079c72a820d00f2073400185d900123bfc07582470f6e1eec3b6882f016e3bec03084fd217218ec6408e3900e60d34762830d1dd102de23d80311a4207c474781e71caa083400185d90012073477f80eb048e1eec41787b70eda01ac71c8ec500e60c3430c852a80e7131427381ab0a5900c600181cd0bb201cc77c80cf190200c474780b71dfe023e06d80091382023c3b78f030f720e8205bc0b71caa07a40a0c003021f17e478040df9dca104477440b780623a3c0678c810006176400480b71c3500c606780731df2073400181df04a2098c72a8be90282320406d805b00ee3bfc0188f0501be037427e84791df5037e64080090ed2270206ec2150f3a204c965831b07ae0e4c1f58ef68063085401880090276270426284c90ed23bf43ce8e190ade503412440cf80e618ec77c407380e6036c06e8287190101ce0e680030bb23c040398e05019e125c2428eff1df613f40ab40cf839a17640048c8124023bfc3008e8f016e3e7a039cf01000607342ec80090002043c0b891471e06) (q (ReplayFast.packedGroup 6 0x1145b1870d17861d243888b2f0e1e2edca5d829102560702022c67706a201141fb82eb071209ecace404580821c345e1804520da0f149a340458e1a2f0c33d8687046e2efa020c6772b3900ee33b8295262500ce2cd850c806359dc62595d90b1d009e48280238b86090c1a194488043380463a81651d1500763a49454801b003400e8cc305863b8a00ec2c9058a31f2006cf67193a0b1c76940099e3a3f043198fa8800f3c7c3168faa800b4fd464440039e0200060018c810002001477e800908fa11dc77f80311df1000e78084850003001c747800104463c040bb815a80033bec0038e8f00023814001800d0ab63c0c780818d232a07348d28d21092e009a006c0051dfa3bec006875b000a3bf421c8503281d000e7028efb000a3bf40018dab00123204019801d00421d6a00ec03b190200347028efb0ab63c0c78080031b5600cc0028efd1df610e42818009003a3bfc073802300dd007677d80071d1e001477e8009203200742b784eb188e348402f88168077000c6d58c81006600347028109000a3bf477d84390a06001c74780091df206ac781803b1dfe40642b78f15188d00ee0028efd001200c685182fd0ed100760038e8f0be200040b1400d800636ac7028109000a3bf477d8503000e3a3c0048001098a003477f801d1df206ac78185130209008640788110f2a1dc4056966e803b381400680b91dfd003626280051dfa001c74780010992131c6908ef900a24bac9879133039a07e472a800d01ce1f02006c215000636ac0848efb000e3a3c0028efd001a1e443c9879f195206a418d85711e06089c48985211e0e0c8c1948ee9060a3b92006c0031b5604240028efd1df6140c03080071d1e01f40048f171e063c041138491190200cc037811301ba1da2003c01d001a3bfc2ed80051dfa00240038efb00423be406d8139190100860c8800780423be40038f008043001477e8439003a003477f85db01d6141400484c701b614b4640882b006243444e64007801a0084690801d1dfe176c075821300120004248848f000e1edc4158045048d003600e8213000a3bf40018dab001202e477c8041001a3c0424b847d19023bec071806f0eda32a2006c00d04d900c600e80030122156c0a0803b1e01003605780031b5602e477c8041000a3bf400e8505001201bc3b48c1d1df63b1c0068f011c0a125402680311e0a3ba498b814f1d9d00c60028efd04522534018404d80020c8418e83231dee3b947838083234101160e680731be10076780801d1e0500860018dab03aa009a00ec021000a3bf400e8efb0872140c030807d000636ac0048001091212442478eff19023c14075803300de4c5c00387690f4220242338ecf11fe3bdc108923d287e3b946bc822d0462395470281cf233e3a9c6ec4021800a3bf400e8efb0a06018403e80031b5600240008ef90042144c24b849519023c140718ec722a24c5c76787691b3e204c18d80d7045a08c472a8e05039e05f2010c01d0041008ea12876880433be477d80051dfa3bfc26380031b5601042818f1a803b001477e800908ee3be4219847d1dfe03ac26384852201002e7cc85cc800b000c6d58f01003a3a3c0028d2103aa009c23e80051a42007474780031b560754013800b1df20104780800901d2131424b813b1901001600e8e8f008a3c0c109802109c63bfc022805b039a00842718eff003a3a3c0228f030bb613fc0118efb01d61314780852d090a0014640404580463bec00e8e8f0042138c77f80eb1e02000c6d58045090a120c62a8e5519021dfc2b7804d0bb2326c2e6405b803a3a3c07580091e0601742ed8246808b08b40674023800636ac00e8e8f00463954106807900b6011401084e31dfe13140058ef9010a0004049831b01ae08cc0478ef6812713f4218806101d6010440995a08047016c01084e91e02008c0f6871d0bde287a011c0450002021402d822d01ae1624a38940b002a028c01183e70bad016e01084e31dfe002c77c84fd003a3a3c07584c5000636ac0048f0300ba084c2ed82470a5a07340e7882b000a39548688c81012232da022c02109c63bfc27e801d1d1e03ac26280031b56002428c84b31e06017410985db048e14b40e681cf104e395400694c31c09008600e8e8f00163be40018dab0012000402d8eff01d6008406984f90a2e146428d8efb1e06017478382130bb6091c0e681cf2456029472a8c81002a428c76381c50ed215bc428867d0b750086010801d1d1e3c040018dab008a3bec7fc93a30ade121472a877f190101160108f01012632049158f0b078201142f785e6808b024c6408f0b24560734022805b1dfe13f40308021003a3a3c07580031b56287c72a8ccf0216166c2e782331dee42f4772866925f204ca049c05b1dfe13f40058ef90862018401085a5003a3a3c07580031b56010425480091816428c763876910121e7465b86d90126176450f8e5500f2042c10681cf03521d4caaa85470c2a4182049c00900b63bfc0058ef921461dbc3dc84fd00c2008400e8e8f01d63c0404280031b56000408780d70636024c72a8a1f0b1236842f785d7005600649c993ed24ce029a049c079041a073c96f4021803a3a3c02d8eff01d6002c77c80031b5600240008f0309fe084c2ed805d048e092c0e681cf07ee48ac0528e551902006485184c30ed2) (ReplayFast.packedGroup 6 0x1d1c513859f1fe645ec5054299898a3d7c0e08289a0b6540213cca2d00b628943678a230ada523c4fb828904f20164505867707223bba13cca2103820a4413c42899fae197ca4789f7119a0fdca688d2914410a1e345826f186109fe7fb92370e2a0d1414887f12d0a0c4213ec3d92b2107ce386887f0fc607cca9f427b8b3e3fca13cc67524d509be3a492f481234c5c048426d8c7a47ca0bdc17b1945099e328864e84ab513caae42518776493210bc74f042d092e08c815884932c7498242478da252e2122c22b074d090e34490c0847b1074a7642378e224212114c8f70859089e03b90b4844b1c343b342238cf2137210fc67711d9085e05f8f42842b04bc2a181a127ca0a8c9ab420f8cda0b447e5420dac4e32ca105c359192907ce822877a83e34c5c28882cd13a60fcc88541df8cce40520eec3a31d0d074e343902b054a0b7446d40738e0201ca0e2c389011d017e34386e3003a017a0d6c45526d106ae25b823c835319dc44441919846458a0c1c291220d02460489106816f2954a988a6680c736bc6b7405b800202dc5a48667202a016a000cb1b06b202dc5a48001168e018c3958a292bc62d2a0abd4d52bda1f6c35d88392a65040e2a0947a816f1b9c05b8b471fa6223c4199369008a194c59c40b9825a011205bcb490cba01a65f180a480c70a9c36d8b3902960e0c3f089f10089016e59c80452a3228a2000cb1b0cc20d640008b4b0c3a0a44a9d40018cc2581400082f716362d2ca8f8eec80032ce402285410002048c9974001870a016c03191ef168e4b54153800080c70e148f7805b008a0e145a382a70002328453c945305662d2c21180d52326096c6e1812f1511016e1c28d6d200e2d1c5a582a7000629e4a2982b325aa108c06a825b23222a246e1812f0089008e2e1874700ce008a018caf5051e29fa011c0232d4e018c24a80232d4e055c0314027924635da011d3450b861d1c2cb803100b609840ef8bf90b221b040119211004d016e2cb85c300623b34034874700b6390c47386c11189016e2cb85c3268a1d1c98080b70d8216345fc805b0c0e396448483e72a59016e02d8030816f00c4154805b830604f2018c0690b861d1c2cb803101fe016c38e83b925ca1d0419b80b71fe6375c05c405ba3ea4852018c0690b861d1c2cb80310b221634360873f255e19c2018c0690b861d1c01882430e821b045fc92af0cd900c69a285c30e8e165c28d86690d1e24142608473016e02e472c810101f203cc2b285970062313c2e180d906f601a41c5810303820a4498480030322016c61641919afe373410e80351b9236e46dd8dcd09fe0bbc13f410380d20e2c081908d2a3a36ea081c313289e000c8468dbb057a30f205cd3450b86344c1da924b17f102de13382552aa101a69a285c30e8e02e4034825713ae09ac06b868f0e8101a60c885c300d21d1c2cb80b70206360c3a083e5038600a494c866c82075a9c29d85c30172374ca73810308461d1c2cb89ef0719040eb538191066e487a05bd6a70b861d1c0d48e2328921d0419b8103016d06a6b5380b90a76374a05cc1910b8601a43a3859701aa030c06981a92d4e143c29895490a2a02e446f41a981a6170c034859704c612fc46f41918e8e165c817418788520d14165417d85ea07720bbd5d52b6d05c6333904682c73c740abc4890c3505463a49396829f0d64970414da362410a0a0c661060504ee2ce9278827359ec8c64133854e1aa208dc59f0b2e167409789fb13fe28042b286dd0b3e1d2c9f3870314f61b842db8ec11f89044e8cd91750851009657a9411290d004e012801326aa0a72087c12f290d043609789fe82171cfc9ca86c6821355ec30e41058e360eb41d8836d1e7503ae183913881d3068420a40e787be417a070cacf16220f3456f40df9d9e251206ec45d08ae0eec9d593050372263c8f2825d0e8e41641d9939b245a256206dc26b04ae1a4c74680d6819f0a4477040b9a8ca185c05bc6c118bd02ce2b88db10bb902be42487eb2a15017e34386930dc6017a056c38d011d0296a4981c08123144414c829b22161304017408f854e000a039c0910c35017e815969f25ce0caa026c5a1078202843658868808b01145df86db2ce201340398eaf00060e1452886670c3a2ebc148814b070643e41b8404580e601340228af1011e498c02f408f80e601340228af1171619d4a74805f2956166c5e1870d011d017e039804d22da2944332874d175e052c0228af1176e11c42a38bc3295a250487e83d90cf6017a049d4b3012311dc902408f80e601348b68a51205a2a9a039cb6306b201cc02691cb05220fec66087f9177e59c43f18fea80e70114578804d078a0f441e38bc3165e1d1495f405fa4ce2cba026cbc10cbe2f04026805d97c60702026cbc1008a2bc40268bc30da2267c02c865f154e1ba4447888d29761fa47ec8291220e12b45978bb70342220a026cbc10da20114578805d165e013402c8aa70cbe52ec84b86e90522223c3f48e0716c60ef48188599176e06841ce82d1062e13a4338404d9596013202ecbc1019a01148838af0809b2f040228af1009a0a945df91070522016e32c94ba809b2f049a18b2e808b0114026865f178101360268bc300a31c34020404da09e0bdc5df4045808201145b1870d0e222f0c597804d178243d48278bbe809b)))) (q (q (ReplayFast.packedGroup 6 0x269a1c5c7491c790dee3a483b707c218d44df837b122a06e4a178e1f27fa0ec21bdc07900ee269c097906f24b10d3649088bd12350d2e006874918d60d2c481834d069f15ac464434d869a23eca6a907b28cd0d3636f956f0b4a4f24483434b80f201dcaa2800d025204bc12ac56b11b902762d092b909ee027412a43478a6a3a5219bc59920610c968a28318863b306c475423d847a10a212ac0852655089e33693f10ce106668468d9682274dd46fd40fd8e2e1c6467140138dae1b745ee400d8e9a0504af0831d070a003400980fb0699004e18e8385001a0d3400680fd2716199c7ae400d8cce1d34009942b001a0664159840d09490036a158013001a044c9f38c6f214a4c9473a91af12fe0a14113840d1c15089e6fe84a4822745ac113400da7ce004ca15800d077a1874b48861b289e044c12a8475260e0c941a383371c823f0a1a3d2c918a50cde160897525e50c967d78f13058232d212ac61b08aa129462a83248227004ca15831d070a1d340ad811301a6089e98191be83330d3c37086430e05004e0098348809f26541d7401380260c740cc83850b2e46148db80bf018614ec366936a802757841a4831d03320e142cf813d2c52513c009841b04d617f433384a729fa31cc22a8edd04a9004e3a68199066e1c6c00984290b2e1f0cb1486090a6612bc7fd866c80270c74b14944f052206641c2859f027a1c6c2ec83f7078a10248ba801318820cdc30485330a76013c4ca91c302360dc444387d31bf243a41cb82d11dea3cbc852866708e631b42ff8c29068e313c2848226866f58a42f48667282d06663a6837b0c2214ec18e83850332012c8db8f8083331d341bd938f0cce1b3419b86110a760c741c2834b2c5250ac8d7930f069239d488d944f18825a64a8884032406046c641819914110cde19b874d06f6184429d831d070a006485f866708aa128a19bc74d06f6184423a8337271e42947c0437b8e9a46f418e4337ac521d3419b84730a664a3a1a7c2b301aa1d921a6d1b70b7a3e021a5d19b1896182a1a4c6670c39092eaec824b0d8d0d1e7938c2d1bc50d0665d945306210cde28e91dd0cca407a145ccd9030b54640224121a636010a072d2ed056502d638695ec801b00343a68140801b199c30e831d070a5784090800d009246dc89c938b0cd9003618e838502420a2c73a8159289e003409e86672856061405a80e485170d2452e40e5827a31cc61480e513ea27fc0458a4082435784a15800d063a0e1409089ff1482293433f8a6082430c74a27800d070a04f433381210836466c8c280e482431d34333870328560ef418e800d070a04f4af081211882056c08980bf095e0bca12acc2d1d82196c1538f2a82430ef4651900f2076020c2148c3321e604820c2c00d063a0e148d2866720c6469c30e92d920ae542207bd0a10235028e15a828b25aa4472031c3d90abd013e07b804f2a12028c27694e8801b199c031800d063a0e143a6870327ce1b845ed8a5d1fea2e5c55f8b4117622f4c5e6812d068d018e006874d0cce1c0c9f386e117b6014457d400d8cce018c18e83850e9a1c0c9f386c3069200348d2904f15fe196c2af83c507b22b344ce81b113da07840f38968801b0c741c2800d030a097c8c28254801b0c741c280630c4a003419b834108363abc637400d863a0e141a493e70c4a0d2c20d919b01ca29e415a944f001a309c33e8afe869707fc95b8c408693413c5094341830a0c741c280630c4a0cdc1a4862506810d2663792d516f50cde73a911a830b0c741c2874d0e061b0c36093e70c4a0cdc0c291fb018603f45bd9065215a4eac32094db0986453219bd3e70c4a0c741c281ff066e03ec9c58b7b21e619b219bd1b704ab16f430f40638c4a0c741c28063234a09543338336868f14a484140638cce18940318341a8a60cde32d81fd854e3c8a031c74d0e060efc2bd82eb039a0c741c2811326aa07f4619863f0cb6018a0fec1ef03fa0484619432f88a61122195ce99219d0ca6562812f178d0c9e0478323a5aa514c212431d8e9a199c3854313866e462a186d5ff07a24f6c15b887285fb16b438688e305fa50ac17e94c508b20c6c38f85d905b2570c45888b70fd220cc4238861062614bca2241cf8732073c1b942fd864616b417e830d063a268c5ac431d971a199c80a9331148d0c36191831d07b21c9c45c88b70ffe218484e830d1d462d4a191c31b05fa0b645c7831d8b5a0534458937a829b20cc0a6431b8b5a1c344d792c485fb1c34ae188b1116622dc3f488331122218417e8313171e570c45887e9106622dc4308313213a22e43ff85ad0e1a0c345a983cd047e17841ff86a510c50c4e2d685410aa638b42ef430d83be28fa181c6e10ca90bf636a89af0dd10bce3368e0b27163f72156c3c12a690aa67b593ab18022d74336411b82360ab402d411b8546199c15182f32c5228ac15382a9209e282c9c79691157e288c09e82b1023636ca179c2a305e315943a58667070e1c2a177c2a3055a1b3402d42ad944a0a8c156942b14410ab651185290cea0aa415186670c36112c8218951106e12a43b08fa30cd50aa632b861b0896288c151865b145650ac17b9629144a2884517805b0a5225443c2901c854728b432f8a2d04f228bc052829109b509e65168a2504f21b3c91c82a313ee427c51142a38046) (q (ReplayFast.packedGroup 6 0x3434688835f1a05015601982cd0cd2545c05083c100f201dc02a85a12d2606bc6868d11040e340c3908123067106be1e094312832028403a8221035e509c0178053240d0c1621883ce80ab00cca8b82cd005a028403b8ff92766130c01583a1039659cc1e78275086233d46ad8d570ab20c1402a896a860b01f420c885b0bba0c144c989d5099e00fa218c27500ee0d7c6af855b19ed0f3e03b8d551a9e33c42ad89b5138616a44d843a18066545c166802d014201e403b8d0d1a220d7c1f68d0286bf1c8413a89e50b4e2752019c02d014201e403b807b006608b41198d0719fa19a483685cc806700b416680a12b8a408468392c1275e1b1a016c03300590ce61d08954805b01641e0802d03f71d1471e402d8b3602841e0807900ee01ec21b81fb005a081467e96931a061144683807900ee14a425f92d71a1107ee03c807b130e279400086750e1a10c202ac9e5079a0002016c02d1f62030c060859b036e028403a833920fa13040fd835f05be00bc1e7805300aa18821e7c4c100ea166c7f98cb911ad0d7e1e08317062a446c65f41fba0fa13042cd83c11e1a04dc1af832505be50647fd81fb062d0ce61e080a103663adc2cd807500fa01dc03d858b1a6235446b1866b229a0b7c19c8275079e12e409b8f0c879f01f403b8cf30ab635646b084830c9212146b28d25058230ba13ac96313860f344a3402d814206cc2cd8ff300ea00b400b82750b1630e433595b303b20ac403b807d08920f3a13ac0750142166c01681b3078209d409b84390cda19ac16e84bf1e19112637e8d48887356ccad384bf0cd23fec18a402d836e06cc1e0802d005e0c9416f94192cf656cc705402d836e06cc0168e53290509d60db81b30b3602841e082750412446c18c8ef106cd07ee3708c5c81430f040fd87451c7a07ec050843906120d2221cd17d086b199c30d43a7874e4a4a217c82128b90986a33893883f7028403c81fb04c20b34182896b130e000433a8eb8860b01e403e807700f6106440d88c3085e256a130c9e504c2264a0fdc1fb0142166c21a8439014201e403d8033086e11242298e631ce60c24182833b2d2a1812229c07900f614a44c9893d252e1fc445c8ed11301112605084490a5211464c983cd127911261e0807900fa01ec73c8e63060a19a471e8e6d1d021a7c73886fd1cfd10e635f8d7d243510de03c807b12b6590c49c44358142261c33a803313ca1c344b5807900f60004218d1c5252d10be49e898320d24a5a20cc07900f643a420c896713aa4a5c4a44419a1d2419c03c807d00f649cc1ce895484c301e403e807713aa270c461925b225907ee0fd874506920c2416b41fb83de3fca01acabf006907a66938d750c66356a01ac177006a58a42b2859f0e9652bc1dd82610a6610bc30581fb03d208b495a841909324f9c2eb8589229907ee2cf874b0aca182c1dd9629086207ec785929f002a21c420cc19518821062218c1d900f201dc03d8cfd1a0e3f9c3348cfb1a2218cc3158d0508fe343a217c53300ea167ca57874b00f201dc03d85f503ee078c4828c691a1a33f4683833b066219a46818cff1a220d1e390893506ae25da130d4af077607642cf874b00f201dc03d8ce70c0e50a413081f703c633f46838d791fce344467d863318aa341201ac74b0aca0d1c130859f0a6a50a4463931d2c52076403c807700f652bc9d581f703c63bac20c901b19fa00d428c8d7912b204b48368d110cfa26b2212c07700f6087a210c6d72c99107649c95a912a9106603b807b11aa232c4688415a8ce10463f683ff8f9a087a1a5c21f2c26449a0bbc177069600342b4807900ee0ffc46e90232a8e240a1ffc00d0ad20f9c1ff902311910ffe1f395e7025a494c3a79095136231ac48343e7869e0f5e3d5905b2d650d3e03c807724b10d2e1a5891500f201dc1a783b712a6519c3f787af07210d3e1a5891502ee01e403e80771fbe273c4d39235108a49621a5c15502ed095691a89a682ef01e403e807704aa0d2c0bb89cf134e48d4424884f20b620d43d89259122a558c498834f024642544df434f84aa0d2c0bb834f11e2096c03e8079139e269c91a884b104201dc60288c313210d3e1a5825502ee273c4d3812d24a505de0ef834f07ae23741eb807d02ee265a1ebc07d00f248d442787f110962084424883524a61d3403b9339025e519c46888c92756230c46c434f869e26c21d0d28728cd0d3e0ef88e52a32266a1a5c25513be271c4da854700ea01e403e8579109e1fc4a33805b06961b7c615956f070a1694a9588e8869727944da800d00f216dca95834e84ab0d2c12a83a0869f15ac474425587ae00343a6825518d60d3a12ac00d04aa003403c8077025e49643d58835212a15ac47043d78e9a0f5c63583e707fe2464ac4890687ff01dc82e43e780f201dcaa3890c87af01143a6807720ba31ac481402783b201dc03d802707ae347469186690c5234aa013c1d9079e01dc03d8d350cd2009a1ebc0770c5618b46af86691a5d0f3e03e8077239a34921d0c3a1122a0f2603c807b0792016416689912c86254a1e4c3a312610e9e411927a874701dc61f43a1869627cc386807900ee0e841d192a3134d0e8e33b89308743269c03c807724b21e9c874946712a60dee8668090869701e403b834b06f6254ca3387ef0f5e165448a8391a4b2) (ReplayFast.packedGroup 6 0x6ba0cbc929032e4d1a0d7c07700f606bc9588934835f0f4403c807d24e643fcb50419787a22752050c12d2b4900ce00083bb03f600040168249004e00cc4f2892d15ce0d5ca9f4033806624d4490870d074d00ce03e807700f600cc33b821f0f9e208c461945d132500ce03b807b07fd009e0168001123e25ac01389670492256c33c92f10e8a25dc2179292804f00b448f807900fa257c91a959b109100060008033005a01f403b807b07da009c050891b12aa0f4479a8d5106ae3d241989134814300b4019802700f201dc03d8197126a0f1c0504197805a00cc013807900f64a5c3f888b90fda1f34212892d2aa6249a013c079127225dc4b588830fe222e49c08962800301e400085a5004e065c49c888322464dea0cbc02d000216940138197006606bc20e419780f201ec210891a80ab01ec3e4821e804f00b40198054800300cc016805500f6009c0008033032e24e41f683d11e6d065e0168033000201ec0cb807927a506be1e681e0832f01e403d891f1236108449a4001806600b40cb81af000224b42d68926800300b40198197035e000402d85ad128d0006019802d000200b40198197035e16a403c807b07361fb441081e112ce12ec949895a83c301e403d839b0fda1f3403b821e835f01e403b807b12ee24d40508954832f00cc0168275032e16b40004197926a255403c807b27a50286208839a80ab01dc03d8977126a10544aa40278066015401686691fce009c05081af032e072c0ec8c551e4d065e0f681ef0e3a19a422781e129c61bec37886fd032e46940f180c101a20b8c03694390d8e047404e8ebb086d078e7f392e7192106be0168669004e028403b8d751ad21a841b08d408143009c33486bf00ee35d40168fe706ca350434f8d7300ee072c23f81e903b1009e0168055006602840d781e303ca0d9401341e5a85635f2013c6691fce009c0e5c6e12929009ea718669004e31dc0e5835f18aa0f3a013c1d92872538c7f38077081a0ba470a802902ba315433e802712ee24d424a86f706ae32147a541e3835e0284016805506c200b4019800129c601dc0f381eb0bb61a8434e8d151a8607940f190aa83d701dc0f386a11a7d079e03b8d3d068e354a0d7c0a1005a19a402a803303da07bc0f381e10d7e1c74000844f035e07aa0cbc1e103ce59a40cb8f0b18ee072a0f5c1e103d61bec74e41eb9d6a1a8474f41af8cd2113c7f385db03d659dc1108e9f1bbe38ec0b081ae84431bec37f86f327d2076462a80de83d715ac7ae86fd1f0d06be465835711a9028602a8077005a00cc000866901422fdc0d7852303d616b4493930b12c507ae4bb930b126906be33480771ad6176c6b88d1903ca078c110871d28721bec379930d2cf23512050c02d006600043348fe703da07bc0f086bf0e3a113c05085db1f7a1bec3798fc127d2076462a800681433a7437d8ebe80ab0154334802d00f201dc0508d0d1d0a1afc73e844f0d4239ba050c055005a02840d783312a1d06be0d786bf00f201dc6888d0f0d3e33fa0d7c07900ee1afc685807900ee1c0468040a1805a01e403b80a11a123a042278e6d0d3e39fc03c8e7b0e0239c2050c02d006600042ed8529035e02844bb895b0b5231dc4b341af924224d463b85a91251028603b807b0695015603c807b1b0a399c35f8e630142015473240a1806600b40008d8500f201ec2ed81f71c95015603c807b0dfe3972000c07900ee01ec4b589e5000224b42089296806700b403a807900f600ccac280550142539ca8b86691cce473c1da8e4b1b0a01e403d86bf089e398c72d85db12d60d5c49640a180aa00cc0168745014206bc03d80791cbe36140fb844f1c96396c1fc891f27a624e20d7c033005a028439c866c8143561436f866920da08cc9698dd480ab00cc50f94e7249e08ac1f540338e8a00b4019805500fa01e403d8e61005a028482982851ca23f9c72b8033089e06ba050c02d006601e403e807b20da02847308fe71d7a395c142844f1ca206be15b8e6a814300b4019874500ab07b40f7871c80671b7c683803329ce4ebca4f40338e8a1b7c03b807d00f634c468390531baa0a3466a8d631eb646a4a1b8d5906c233cc2ad926d1a7500b6050802d059a00cc02a8d07035e539ca8b9673048a047c4e241af835e028402a8d0700ee01f403d8d31059a0c146a8965503d50c1603e805500ee02841828d67005a0b34019835f1ac50c16050807700fa01541668d07201235440d7802d039633cc0198d6304ea156c6ac8d6108ee52cc03b807d00f643c469841af805a0b3405080550066152403b807d01aa341c0e58cf31ac653846a881af0a3e0e846ac41af80fa01dc6b1835f1acd015601982cd005a028403b805501aa034cac2851b0a2e0fc418281af03964b04a1c86c70dc20f3c0ec82b5086207a202ac033059a00b405080551b0a0c1419c86df2a4a539c122953c86730f046c283db00ee01ec8048d2d08324dfc8948338883301ec03b8d85039633ac6998ff91a5e0e862ad827486731f940158111223e3014261430580660b34a8b83ed00ee028403d8d370066545c69982cd005a0d7c696405580660b3401680a100ee19a4a8b80550dc20fb40ec8c55056a06bc0f481cb0609015601982cd005a19a4a8b8055103e06bc96094390d8d06be0199517059a00b4050807900ee))) (q (ReplayFast.packedGroup 6 0x14a433a86210c3a112c32b82ab0f0a4c8a03cc027147601e41378a1b00be015203cca7500f2292433a8fcf20b6558c1b88183143501e603c8a750e1a23cc1438041143501e60138a3b11e60a1c50d86770e925344095908d12ba299a02ad04f05b100ce1f083bf0e923164170945924ce02541d8822d2725009e0138a67006629247af905b00aa01d6a80861c80ab195c013803314ce1c3c524867510c621dc02a82a306b200ec3558c451435015601380331492299c52a80550522188422586ee80ab00cca318a48806700cc08d807527c2015203ac059143619dc019811b004e48dc1488621089602da02ac02714ce281c0d0908d26ad00ce01983bb004e299c52a805500ea016450d40758e1e36440d483c5109a0ec40cf9505246901560138a6700660eec38788f305a20b8450d867706ae3f946c88291078a1884a16845719d100ce52a8a07025e009c533870f11e60a1c7228a1a804f0fdc0138a75004629b403a827900662954966856d00a900ce0138a75004629b4524807504f20fdc0488a1b0cf201e41b6838f0066166c1dd81b90ada488c11a831c80f329540138a75004629b41fb856d00aa009c53a807504f2008c1fb89c9071e048c60d907880ef19d4a66407594aa01d49998a5e80eb009c53a908d00ea016450d8711072612ec63b94070cf64cfca3c40759492009c53a802300ea286c33c923726360a4443b861d0cae432c7e840758e220e4c9f0807480ab281c138813d28ed0136091804c804f0154151871f07ee009c03b875125e101de1ac802700aa0a8c4798405298254ea013c0550546281c386871f004e295484686b280eb01d42cd85b3078229c4524407594aa0e4c503908d24fa03dc33a82d109c2292202ac3cd268e286c02a8a490b66281c84487f70faa5acc52a40558cea053a019c13d04e2044c0cc402791e619dc33a8a1b0d162922000c027111e3f4c000402d8122337a013c7e900ea00b4013803312fa519c1438942806700b403e8079108e48d401387e90066260ca3381e28067016403a82870065009e0518291004e015406e40278f92009c03b807b124a0d4417c40dd924201f403c8847246a24a43f487a900ee519c92c891b049223e2051c8470fd21ea4000807900fa01dc0e080dd00ab01dc02a8026805b13143b181c10001009e00080270dda1b440004027804e028c447881d0fd2519c0d782cd005906be44780330faa065ea80910680671fa4a3387a900f201dc019417785c20a1c17940a380f2000444788470fd21ea403e8077014621ac0e080dd924a519c92c9235123623e41248928814719dc44787c924d100ce47d9259128500b602c8155127a4a4c02d4027800201d403c807d00ee01ec013891f0cee49743d587cb0fd6212417f82610522070432f862127f2257c0969259246a235447e80dd12cd009e0008075004e49743f5826107e6256c048829912cd009e000807900f60b3402c8939005a0702000c00102ee00cc1d1891e8003009c000803307ce2492013c02701460a441a440a386ae01dc03d880a806b423c89240018066000403b807b11f200d414a880a806b00040bb88fd00660d4447c403380f201f401a87ab0f4e416c83380a30066000448596b3133500d6019800100f201dc01a890b24b2266a01ac00100f201f401a8903246a2124427905b0fe20dc4a338291220e23ea01ac07900fa00d4051d2350af2151c4cb40359092213c82d87f1069e0dc4a338291220e250a019c17700f201dc051803312be0f5c92c4033814600d401380330e8a065c0bb807900fa491411f87ab0f5e416c3fe83712d6610041fe8291068a0f14a738943077249e418c85810afe4b0c72740358066008c051807900ee06bc3ed87af006906be01196b3008900ce051803302ee25dc0e981af13c9074e92287ab20b65acc4d641af832e00cc4aa83b90876009a051c177000223f401989190046243401387450dbe065c47d8903211623242b58177004e074c03d81d901460a9c1708ee6832f00040cb890328ce1fac41a800100f201eca4c8c0f120d065e0cb807900ee06bc01181e5008906be019807900ee07944d64197832e49143d390e928cd065e000817700f201dc0cb88fc806700040bb81af006623f40f390cd12720bf44b141e7806605dc0d7870d074e256a0f2d27128cd078e048893c835f009c000817700f201dc01988fd12d61d2c2cb92791272065ea3387ef0f5e49644af403386f6000401988fb128e1b541e8870d00f201dc0cb893d0cea4a8c4a1419780f201dc4a192590f4e3f646124035a4b20112019c07900f64a5c3f49116805b0a44a4c4027804e05dc4b98001122a01dc03d802d126219dc10f87cf0f9a1ebc92289df004651744f9402d804e05dc4b9800100ea00b41bd867512a62644a3384b72a4e1fa488b89f2805b009c03e8077005a1eb43d387b1104243a438a94670e1a254c4f990cd0046264446189de805b000448a807900ee0e42013c9cf134e000448a807900ee496403c807d0f4e419c12a4001879205dc01a802d004e00cc0cb86df0e8a00044e389291336422c472856b0282413c0ec40018002065c01688bd0e1e06bc492897d03c319e4ace41af8e1e0e4c03c807d246a2124426905b1112558c33a834c832f009c016819713ca567c4964197805a009c019819728b6) (q (ReplayFast.packedGroup 6 0x53cc096865f00010dd6006856b14ba2ec40968365aa520d7e225843486ab36a4ab1434fac3a0b621a6c3bb19d10d2e36292b2844b19843708cb2839712c4326407380d22d9c33380a516d201cc33d867d16ca19b465d81ca80e701a45b38b5f0cce02945b480730e96011488c88b50ec20d2c5b294c516a619d4112434b8cb63344a158b5280e701a45b38667014a2da45af86dd00e60d2cb14856513562d94361855f0cb6469c1e292ff16a619d41a688b50e4616942db8b610b2e181c2918132869b196c3b090cf13662b521a5c07300d22d9c33380a516d22d7c02285ad223222d445b876110c20d2c2b5945f0bbe28c45a9823b23d62a3c9d58b148697199c0a08b65234e196c9f7407380d22d9c33380a516d219f4039814116c901ce0348b670cce02945b4867d16ca01cc75040a58e8a02921a3c6dd02961f7c41e90732b8215821a0c3730c4e1f4c2d287df25065122115c5d92bc22a3c2b58a3105162d7a0ccc38903310016115800480a7014cab343398cee2baa000c0010d610cce00090b8866300041aa432380021e0a007c001001d0c760008788860b00043ab41939f7e064c01342ff86a60d6457042f9a3aa016a09ac5c702690bbe8749067034256e41ce42e9a89e0d02171cafd0cee1c543ff9127046a22143e6835705c6195c8d3861d17320a447b4820f246e50141808ab317aa2cf4091808724610b8e1ab803a841f14a433b930b110a01ec33d87cd0522083a15ec52123210ade19f833308450aae3b093f6854739d40ae4299876e57941d641dd97562e645c7894f1749060e38b870a814b1b7ca00405d84aa017432f80a5199253143318706814b029414890e480bb017412a807703060a62019c3e100660a940ee4183877a060c310949308962e845dd82a3157654dc147418385220dc43ed88391776060c02c8abb025e51420c1c26f16860a440c141878522189492882a7289e0f14001838d04d2061a14cc25500ee01745bc829905220d645dd82ab174219d491b8b43059a442c55d8f7b071245540978bfc855701648b78abb294a2f8214cc299177604bc55d8297240e2e84151d10724ee489403d8be085330a6433a949317410a66a6691071685017612a807700ba01a45bc82a3160a0a6433642a3960a2de433d82a30ce24a7443b93710cae186c8d3940c85472c1414cc2d1052a0a363f98fca82430d5cabf405d84aa01dc12a81210cbe0174a68961d14fa4fe40978aee8503196c867412183da017c16c40778e8a1b7c03b83f7051901de3a28077053200342b2828108e200342b5856514c61b7c532865b209e28549e782ef2856290c33a8120850315ac33287010502299214cc0772bc628d203bc6cd0e8a0a645b5866708e22eb4096815f19422f3432d904f054e2be46d99031279e04f42d08b3700ee2e4a14cc15f0e8a1b7ca8c93e30296199c14c8ca11772196cb0542998cce1d14238428d8cce5002144cdbf050a2abca8c8a00850b293c552828b17590a06650808e84f304a4a66427586a60d6456c4255977a2f4413a825517ce199c3ed883913cd09d612a8be704c3199c03a4255aa36095414a8b0684ab197c5de8255177a07041488261157a04bca54426183820a445d182cd28c62d1212ac05911a62af2124c3bb295d091633b823f2a4108ae11582bd05923c8a115cead1ec508862b68dca831b0ef43a6818d085a088480a903b0c3906369b9874d077a0634191852b04560636006818d25c61872116c22d1f1a3d12116c69d28750886110822b86b60d741de874d26e60c8c8238e3f095e382a110c3bd0e9a4dcc191852a83df470c1a1856321dd078e9c9866c816f186424f40558dc61b7c16c83891d5e023a018c1e30dc61b7c16c80b703a60e340f681fb0a8e1b7c37182d90e920154584865b054e09a4a08803106e6112c3ec86210f7e0a440c340558dbe1b8c02a41e38dc61b7c16c80b703c607bc10fd04f14fd07be36f86e305b202dc0f181fb03da07bc0d082811092213c82d87f106e20e7414882d10c42524c8be41fba09e2bf20f7c6df016e1b8c16c81e303da1b0c0f7867703d507be57a9411267507b68278b0483d71c3c444884d225a067c1d781e9a09e2b3a0f1c6e3262e07740954183a8c62e82095c6df0bb21b8c16c812b15762acc54585a7054e196c0c18291246e0dc43ec87db0f7e218416586a50bb904ae36f85d902562ccca2288490512060a095d335025e4cec5e740b78dc64c5c3a48023016e0cdc0f1838b03ba1b7c37182d903ca04ac0f58ac103d22a2a095c0450cb62ccc388812a83d71b7c09781eb26662f520f5c6e30dbe0b6499a8b3d03d31c4432d812a83cf4254a48883a83cb2a845cc9335171d078e05b833703820a443649348816f02dc3a49077019b03340e040b78e9202dc33d81d98e8219ac2bf871c816f1d2483b86df0dc60b6432d948b0e3e04cc82780b683a71d2437183230dbe06be0cc80698cbe01a20ccc08f05b1060e81894930b4504ae294867521ba4d7499140f7808a14a45c440dd8a2655c205bccc500462c4203cc44b2d2d009e03c8291004e42341ba87db1072295484a8a5e80f318842258027140e227452a402780f22924a4980791492016450d8677004e28eca688a7505123f3a03cc0271476055453680790236028e388807d8cea21fc82d950100f7) (ReplayFast.packedGroup 6 0x2eea0d8c1b1041f01a455d41b1807a2a4c55b81b10e1a3bb41078291220e29f20d8c03d152609543a282f71572413c0c381b114f9083e01e8a93041e50ac54f428586362cda13cc00f190d00f601e826580d22aec1298bbb26662f3a129c12f1775088655b8045266a2f2a01ec00d03be159402e8289050a00f412985410aa620cc42e88311fb21c342d6911929e2478201ec22105d600342b281df050a0174386828917962abc52c905d047640b44f89353113a1e643ed84d5007a05ac41c888b0aa61ddc2a28780844300342b281df04420172129d51914c50886110825305124ccc142425397962abc5d68a5913e253aa110c71f0e1a52b4534951900822be210dcb2511822e7a0fdc00d279e024c0e041f986c254741c48d3883eb280c02241ed8a1e145433541d190220c72046c1d1011907ae1e2819f2c21079643187f711dd0766226869b2a75074e312832683830b340dad317077205da0d8c3c5257d00ee1a9803a83573dc467788b88197433c06582fa8333155c13e41918cea560403d41878db64224843907082571874b2586690531049e2d080972b0e0812080c36b296d03fe2d081b101020eec02b91132b0e4e4c87d40eb8b4206d404083bb05520b9c1d5838b005d036e1cb805a80ab177406d9208803f008c059400f80d21b8c75780ff001e1b7c01180550c42187454e845522fa123c24593190c1200241c4801f19210156007802301fe1b7c37182d90202186c084917d01d6196c02a4101801e03fc32b810100ab003c14883710fa61f7c3ec87bf0dbe1b8c16c8747030e0152080c747004604043368307073e42941c741018dc63abc36f873327d600240cc40ff801e46ec8d38459292630848d5913b07424faa007c069001d03ce3ea883317b2154206dc5271e3502ce38f805c815b04bcb0d40538012054201cc70f0b4e11ac80b91e0805b0a1c016400f8dbe1b8c16c86c301e6003c8278b09007202b4016805a80731b7c02c803900a502b636f8bd50a822e9433a8711246e52fc988400f81e61b7c37182d901fe040400781fb291615047f1821f015a07a4988844b2916530491b40ad8dbe522c37182d903f61b0c1c98e1f077607b42d380ad071254741b081eb0e6e3d02056c3930dbe522c37182d903f61b0c1f081ea801f040407f86df001e01f40f2400f820203fc079812b0dbe1b8c16c81910dbe1b8c16c86c900fa2e644c68ba1164e0a9c2d39333015a036c09881270c2a184c148800f06e220643e987db20b6419c41c8861015e3f340599042825703fc361802c820303fc07986df0d861c3c3888101025600b436f86e305b248940c8ceaf16825634047412b805a2cf499a8a8a82031b7c37182d903f607b40f48e1f266a087a07fc0f30dbe1b8c16c93171d5e524c14880ff00b2374414381ab0256015207fc1fb1dc2087ca6881c481e7011436f86e305b2413c57a89a91d5e023c1c4803316661c440798291246e19d45c78059066e04aa079d49300f62e3a06dc6e31d5e1874310848f08aa4c6479040ad8e220dd443387d317b1014e56081c117c100e619b80548023553479e40098e92004437186870e7a102c8f78011007209940348009004d00e63a480670d260642004c0110dc61d24343873d0816101c1f08e47081e019c349890101b601a401c825f00a600245cc405382be19d48cd8053029637b2029cb3d04f22aca01cc6e30e921a1c723806729ea3532004cba519b22a82003c00700110046034801104ca00e475783a320da102c0b840398022040407980ff04be099407c80bf074e1d2402983bd04de0c9418a905505a219a40569409071a199c00694970c3637cc23b8c83189e0bac6398c2d18520a9c32d80391de6383c78e8f190642086c9e140ad878a102c0b88069211a0d52029c01101fe097c13280f901860e9c03480ad07c218c496a840b0e6a05c416c8027043e04a4648940703a6014c11041d38d8a160ca9e40ad815a199ca7386df1ffe511cb2540ad8022097c13283a700d2522c846856d027a2ffc83c401180d20044aa88253241e0b6475780ac80230e9c98b81d303b241b4a8b83e30021074e33593170e920ef4818938318461cec3a081d317e212fc9ee85a303f218fc65c831883b301a416c8eaf074e1d240fa8fb31ba6076420b808e83eb19ac33680690e924bf46118741293a0f94318840b20a651fc01494c70c422a740ae85a3091e07d412d96a3004d0e9e03482691d5e1b341d1c0ad05b10e86399866c83a70ef40e9439b9f723f0c2b88e8283a7106c0e943918e7e148439e438fa6321d021c5d15f28ad0d765fa835d0b9230321becf7728090dd636c894a864748dc58b4007800e18ac3148f10843b08741914355a1422cf49998b32869f455403940cd8a8e0bba000c2470002033416c4001848e2e5c0008349052219d491b8b3b069e1c3c0488bcc869f4ddc1a44247800201645588bb1025e4cec44e9261179900060008b6f15f6091c1a7829509ae1b345ed424795f6091c558800116de0d4433b9563052a416c8e58f2d051a3dcc1e28b3b05a20df45e6424780022dbc5e9823f06a900061ba8000838304bc99d400185b2587457d83bd00022f4c7ef8bcd0e1e46640e0829128962e5a000c2d917620fdc4db961d15f6091c376948f112a225c558876110c201645cb81c10522))))) (q (q (q (ReplayFast.packedGroup 6 0xf2229c4c1007906f60de803c88a3160c01e444f8b8200f2224c5cb0079111e2bf803c887715f401e41b9837200f221cc54b00790dee2a6803c850f166c01e40dd8b2e00f2027c3b7009d00b698b802c8103020406e42178186085a114c74f0451089e98b8286835b0b841bd81ad044d10de25492dc886b1a1c371801c8863036414c442f864a08fc18e442585f20f6417841939e9239a42b88f4c8217064c438810a884316a445641b7836e00f20dac23f036910763fb869b224901a6034909883f301a40fc41e980d207a2018c06900611066034965e83bb01a40ee42e380d20b8a10fc069043d064e0348192804f01a4013401380d2004a20ac06909b1044e0348112882301a443a402580d20092070c06901c10b6603482d8881f01a486d440b80d25042203c0690c951016034948a87ff01a472443fd80d254721fcc06921190a5e034829687e701a466243f180d237fa1f5c06926290f9e034965887c701a4a9c43db80d2553a1ebc06920210f3e0348910879701a448b43c980d2276a1dac06913c10e9e03489a8874701a45d943a180d22cf21cfc06917a90e3e0348b1e871701a45be437580d22e3a1b2c06915d10d560348b98869f01a45ad434980d22e9219bc06915410c9e0348ac0864b01a453f432380d22bd2190c06916110c760348ade863701a4588431980d224ca18bc06917090c560348baa860f01a45a8430380d22f7217dc06917d90be60348bc885ef01a459342f580d22b3a178c06916650aa60348a96853301a4545428980d22b1a142c06915f909d60348ab284cb01a45554255825a5332129c38d04f109267849088848f39dc7d285711f3908e6798803c846732ec15892d51ea108ae1a9835915b9088ea428ed50699088636394230a22111c1dc851105c23aca10ec38d0a9d086e372836e841f15b424f4139862204e418b420b98d600f20f8c58d007907be5898b2883cb1594006417d847204a40be41b585ea518209ad3d1007900d601a967e812303fc15440238046172409a408783ca50ac5aa81b50522021c4e58b72810f021c0da829115222d5433a8091059a0c8a048c1e50dbe021c0da8a9101222db401182492aca4ffc852822681232d54048887710ba07949369432836b0d240f2408783ca0d240f28291010e2dcc0da8a3302520d9403941b5abc60792043cb550cea021a048c09116da06d4b5a8b54812320743ea81e516aa19d4294931b10c62c5c386870f16e600f41b8874501220a449788ad70c422a44225822283cb01a45b8404d86e20dcc148804c836b1c34387801f16e506c630d947d0c3906ae36e90f682ef433401e4157a2ae00f20a7cced05f104962cc803c81ef2e5c0a58a4681674c5c0f78233215a4e0c06b405d84da12c201ec05d0e1a02cc01e942b001a077c2b2812501ee2eb40ab8b9281ef04940a78177250a03dc80e4177824a1c340228b9d02af19d4af6414f816619ec0a7867d06062f7a0a7c5ad029e20fc420883310be17749e280f6829f16b40a7867d20ea2ee20a7c67b060602ca092c0b314c62964521852929ee4074532867b060500f6059866700ba04945b580730daa00f45ba85ad029e4a1488c8fa1203a28d4459844b0a4615ac420886f0939053e059812500ba19ec33e8b77298a0c0a01ec12501660174386803d157e010456c412580ba0f4438680b3007a07cc6c881d90cea0a44660812500b2061c5cf412587ee2c0c13a872a81df19dc0ab40d9879a09fa059c069016600f416680d9174219d45a19225016600f41e080d9174206445f0859f2c76468c5bc814f04a902ce05993d500822c1206cc03d00b22c1433b805d292653148d3829105b2195c1a9867d0d5621e43de958f059501de1df91ba807b00f402e807703e500f602e803d152601dc386927d00e5021e386834e80ef01dc04380d901de15a43a5803d028209d433b8ad916061cac02e40ef80d219dc58240d980d201dc01e80d90e8e1d2c12a8abb16f2274433a8ba1050e094c5a18373079a1f54b5c40d980d201dc06c813b01de19d45d040ef80ee021c2b480d9027603bc1dc803d028242dc33a8b9f02ee47241e2818681df00f433a8b5681b3021c0348077007a03645bc8b190ad205045bb806300b90366132867500ee021c2b4814106b2086c07780d9150d03be03b80870ad2050402e872b17724cd41234087810e28046df8a4f26662962043ccc7291a01dc043815f007a0bc2043c05d007a2aeca818b7880ef088401e8087152601dc12a806916f208ac097933316d501de1108087007a01dc58c8a9305fa2daa043c0770442021c54380ef04162aba077c0770442021c10780770442021c12a835900ee2a1c17b80d991822ae2043c05d047e021c06c8285168503661e695f50ebe0a4499f910304a5021e11f80870cea03641e681ab2bea1d7c097829119822ee206cd42b1649021e38681e480ef0a24043807706e2558c1489107160101de01e8b750faa1fdc84480772799021e02e871f0e1a06c4144803d010e010456c81b5007a198466094b32d2207c2043c6d70e1a00f411f83d12a0654bc12292a52a8207cc74883cb20021d7c09287f90ff61fd42d882910fc63f6494594d30d061a6c34c821d01b20ae4077808705320ee418b831905b60d9a14cccc116050a26034803d03622de45f08359294a) (q (ReplayFast.packedGroup 6 0x26e412b820799c606b2093c4b501ae049c04b8205040e26848644257a04e51a4aca423d869a00bc3988238845340ac1728663235a326a10ed0671f9a0a1210dc07d06c906ee1c8921c80ff01fc0dd421786b20d3a0e3c49d1f0906b6a588620828f06e4143846882870e2c668834e816f15042aa40b3877a02dc25380b3262e17cc10d8033038102ce25380b723320ef4b1d80b3028608a431090290cd5050e05983bd035a0c440a184a7233258ec00781c7028e008a0d6c3bd01664c9c05b8bf50e9e02cc8178143094e02dc310821b0b9213948a641478166188422a9199016e26e410b80bf0182050c8cc963b07ea051c0e34143a20e02ce0a181c1035a050c05b91992c761d3c10e80b304790876b1d80b7077a09ac12b85d1043908f605b874f0c1a086c06e41ad828602dc8cc963b0e9e09a437581c101670ef417980b325d210a20a1c00f2062007c148963b233201c43a792f5038e17ac1bb83e30fa6419c98b84b2816f14cc0619199077a58ec038874f205e508c0d681c70dd602dc17986212abe2a7415a845b1be21824ab9841b0286000c61e82b91b4906b62e38519245102de0d694230a66030c8cc83bd2c76071c05b82f2835b034c06180c929c902de16c86eb236e02dc32d81ac816f0b441ff9199077a01c43a78291095e02dc1bb85fb0fa61f7421490e9078a0e5c79982f6846332e493a421bac760ef48cc81c7045219ac10d89b8843b58ec1de9199038e08a43a7931727062fd447a80d70dd609ac10e4229a1e20bca0e3c0710e9e007c00793170e761cfc1a183e511ea071c375838d027a36346e685711b8e146c1b741ada33258ec038874f035a007c0078231047a1cfcab7873b07ca071c114851b299226e211ec1ad046240c4038874f0bd617a42e485c7077a08f498b8bf4847b10a439c84a08463003cb1d8988835b5a448cc83bd2c7601c43a7902f0c3a41540e082f301ba4ba416e81ad21e245a433480d30a42071c11486eb027908a66ee8de70ae2363a0d6c74f205e037430d91992c7601c4335814909ca10fc4dc80c30dd604f42de8c72833b003c39e415187fe0c5c1f88d90822f01c48698677064a0bd47b68284820b19dc17a40e78cee0c6a045c12f051101c60aa81e507f207940d683a702461d3c13485672306039c08b8151273201c40ce808b076e08a417c870d020a532c1ee823d03c104160aa812303ca06b41d3826901ce159c0a8939900e2067404583b704520be436b85a50e9e460c915826506ea08c42148105068a0c2c669847c84630f149df408b833a1694091856702a24e64038826902aa079407381ad04ca0e9c178808b241a1c6c06e81a1045210941f1899884531d3c00785c717e2371406b408b83ca06b40ce85a502aa09943a7826923060dd42f4867501160d74818840a833b048c2b38151273201c40aa81e501ce06b43a7826923060dd413283a70c1e182c299822901b905460aa81e501ce06b43a7826923060dd413283a7033a03740a88ccb0c1e14cc114c67508d6120c1788e2105f105460ce811702f217a4114823109ca1444114815504d2039c95b812303ca06b413284a302a20a8c67c422982aa07940d6874f04d2460c1ba82650452022c191422983ca06b46d6819d0b4a1c6c3a7826923060dd41d3867504520d7617c84252bf908a6134874f001e171c1ae86c7272a10a20cec1ad03ca1d3c134918306ea0554132808b205e102a08bc0e70e9e09a48c1856703ca06b40aa8265074e048c9af819d2456345c08b8f3b115208a2073c1e5035a039c17887110e9e09a48c181e1035a07941d384ab05f2039c178815504ca1d3c134918306ea19d471084a68957034c05f85c90905039e0aa81e5035a0994091874f04d2460c1ba8567074e039c1a2847d00660be433a8fcf20b612aa23ec323094611d6ab1919d25f506b60aa81e507f21d3c13481ad081604bcab1905b23060cdc33c84751ee6037223ac1e50796159c88a821f1f9e0b64467828888d7035c1db874f07ba566408242318462159c906849f01ba147495b815d08d6046481e41518e9e09a48c1856702aa51340548d891af6183c05f80c302a211ac06e41ada3320ef40f281550e9e04bc1fc833704d219d4256834508520f1423e8475051206b436b82991f9e48dc3f194f888eb05540f283cb08e911f609781e502aa0b64928855f0fc20a24423847c895b07940aa9199025e0cdc33a84ad109221e425882d90cb611f4ad5828888fb07940aa83f90ace09a409783cb003e003c2a184b30c12332c23e853317e112ce00f83bd0e9e16942e3857306ba12a4aad8428896312b40f28155233204bc19b867507963f3c1448475803e003c0198474835b46640d644ada0b607940aa83f90ace048c255c3710522193c16c865b0fc61ef415386db059e0e0c03581452731022e0458c3e894f1d3c252c0dd205d128e14a8322894337846e086a11bd1058671381611d5112767c485711ce1118e1e8846287b70f6c17d85a70605078619181e106e9122e232812526fa119c0f880291b31120e5f8847c88ff46c416c447d801e512223dc12508ca11a223cc68d08be19aa23ace8d22c60dbe1b789b888e315bc2d1446b8ade175a0e3c56f038d00f62c7803c88d3164401e44678b2600f2232c4bb0079117e25f803c836706cc01e41bf837e) (ReplayFast.packedGroup 6 0x168438b800f0b3e1014168801b018e03141e2839105ba4c5c143867506ea0d248458027134201fc14883092932067c0ff8123267501fe00787170722268400d82870e361874310844b1d62048c03f92ab016101fe00787170722268403f822f0163123c05840c78cea0bda062c2870e1e167c2d083970fd6416c41a83710522318c05dc04503220dd2058c4930329029e04b86750b42025c04e801b05ee0c541a783cd080a0b5c16883972a961fa420e4097814e167c143870f013a02c405d809709960e2a04bc2870b3e1c3c04e80a7016202ec00d8097018a132c02d40c58e1e0f340c882fa812f1c3c38a87ff0e36025c1fd830706a209fc18d40bb813a006c14382f100e60be41e680968163167c143870f0e2a1ffc44287610e2e003c05880bb00e6092402240bb8b3e0a1c38780a70162227c833809d241212a48b180bb0716101ca4040bb8e1e132a058c59f050e1c3c44f9067013a029c0589209098e54c2058c5290089029e143870f0e2a1ffc44f90e90036168438d871705ee0d3c91b8291014e0c5400780b104fe0f1439e867b10f6196c32782d88163168400d82f7081e48da053d2370e36590489280d905da0d9204bc70f113e3f6445786b7012d027604e859f050e168405383490b4e0d52053c6750e2e1694007873f078a167c143870f00361c6c05380b10b4e0e2c13f805a81630a1c387801b0e360e8413f8086814f1c3c38a87dd113e43a405385a70716036c1b8832105da3fda053c08725b60a1204ec59f07b60a1a04bc03f0f0a1ca2048c70f0081006e00d870f00820062041c70f111221340414085886a0b62036c51b1371013e171808680330b340368365298a0b3403683650776006402791bb06360c741fe872b05b101b6166804f063a006433a81f31eae0c6a027c1550033021429182cd00320c6c00d832300da0c8418c83f30b42088c0f5804e810b0b3400c831b00360c8c19085a92b8e25bc23f406d80321d44166801927560c8418d806d0cf60fcc80e828480db4eac03682cd080901b600d806d0a860b3400c831b0d7a0c842d4803e81071ad4add406d859a0c8c33b801b0e1e567200dc1b90035013e16683bb0202006c02780c300da33949c38083075e100c1218019262e56c41ed86e5010a09442b68f8e810b00bc363844108dd020e98b898f08ae11ba036c019262e0eec38e806d01a603ac080801b0826096c20f89ed0cd61a2429082af07b64bba036c0c3059a0eec25a84bd0a1e145c9c3841304b60d34a5890d7041d013e1dd82cd00324c5c0758091040a339404186bf009e03c400d8097137203d42548203024601b41e283db18fe077417c8045074614a46fb406d8776081435f843f0886127c8f38422809f0eec080806d014e013c1b6809c81070b34075867107764c5c048820319ca081404280f501e202c420180bb022a020a05dc0190ce20e94363914d0cd618e4323852a81634c5c07580910ce20eec1d7836d059a33940414085859a006498b80a7009e1b14197898e8037006414380b1010a02ec06280c70192006c0a381550ba502c61dd82870e3a0064058815501fe040401581090d8a0dec1d783b3005e0cec963410987760a1c0158101059a00f423385f708ca081467280a72c5e269207fc15507760a1c00c80d3089e0d2c01e40b187760a1c38e801901d602c422f81470a4219aa075c3bb05ca43b41d840b1850e00ac1dd8101016233944d2898f005e0ecc11c8fb123a502c63a88091849e56b200cc3bb003206e414381010e3a00ac0488085040e08f2048c28703720eec0a384670e6209da015c43908a6119a00cc00f059a006498b8405275600ac39787310cda19ac1739299024d00aea6883bb005658841d783ad05ca0b9c048846f0c42035c07f809701d500ae1b5802b0123115c22e89a480570db4a6883bb0c4200ac1d5809080570eec31085a10762338c0414019803202c40158229095219c415a80fd838a0b62015c4a90ce21d249d58053059a0eec004800f190e0eac1b6802a816302c407e87492756014a07ec2cd077649dc07e82d1003212a4387822905b222143b08109075e19ac33d872f275604dc140821a821303f416683bb24ee003c173929907c61c3c444884d033e15d42d287430cf60b440848137864204841c54109859a08a41f180fd001e0b9c94c870f111221340cf85750b4a1d0c33d88850ec20b64896810905020c72084c2cd05c503f6a82801881630b341b096210776003c93b874907c206ecab7402b871a02c40ff81370105006600c83e30e1e0eec38a88890fba21342bc819f076219c4336868d0e5e4eac4dc843f2ad1006616683e30e1e0eec444884d0af2067c07e802b0032020e173808312fe410431040fd87c60eec01f85a50e1e22244268579033e003c0418109074a263c39f80fd0e2e06b2084c3e3077600fc2d2870f111221342bc819f024e003cab79621075e042412b93aa82130eec93b82cd07c61c3c444884d0af2067c1d79621007e16940938219001e55bc173808305a207341c982690e2e1cec33d8109005e041c0d387a302860b8c2d385b507920c84198957e82870e2c7e6808682131c3c44287610212195c1359479028509ae1f9932284d31c7412bd1310cd5049e00782cd07760b9c17280830cd21d0c39d83e9074a1c5c3639513024e))) (q (ReplayFast.packedGroup 6 0x43a4053923705224c6c3fb87191fb5014e018803b00a60a5c00c801f0e22029c06440538e8e00fc38e403b8062006401d8053016500ee018904b0062002400c82d90cb60b641cf86d90e9240bc98b83bd00ba1054047838d007610a41a2835b00be1f643e987bf0fbe0b2c1678383052201ac0a2861d0c42123c0078045032a01fc4c4405f86e60dc4148804500fe01a201dc3bd07260f1420492510fc21f543f4837107de036a018c0310076006403883730fa61f6c3d7805305b2055400f801900ce087c02f82ef0a8e0a12033c337019a0d5202fc071003e076c10f405380e2007c1c986e30d0e3a3443283c521420b441b78672806300c401dc321052a006405392368063006463880190e22029c18e836500f648dc148861d0cae21ea00cc0670076006420783652ac61f643e68761018a032a00cc05f0036014c05380190d7210d401882d90cf6196c0cd4019a8960a5400c832524fa0c8a02fc01b00a60d841c48c13014e1c543ee87ff00be07e41b8829520f20c7419281d50801017e86c80a926f2545406092a705663242029c34500a60ff2018c3b707c200c400e403b80ce0bdc17a8353052a017c16c865b015e196c01d40af8e1e007c1b8805b05561f6202fc2f5052a1a1c336805f05a20a341c7406780ce1c3c05780a701f9031632b865b0cde0b62057c0a700ce02bc02d874704f603644ae40af80ce0bdc387807c80cf007c057805b05ee14a4053806722c619ac16c867b0cb604ca033c0af003e016c17b852900ba019c1c7838900fa0d6460c8e891825019e00f805b0e9240c41438447001e0364033807d13120b641538bfa815f4c5c07540a7a62e101405780a701d6031a053c675014d026e1e0809a817b096412689a12aa24e0a053c0af003e0484202931706ea02f405380c5042e034c0138137024604bc06b82970136096412695510cd64e0c22f89a08137333c9a78209036e06ccaa8809b0cd65064229802e81a704b412094a2817b0dd405784052062049c1438336815f19d40578337017a034c06340bd880a0a94137838900ba06ba057c67506ea02f40628405059a031c99e800f004e02bc11a8259049a5544335866d27060b4461187e70e8502be05e80a7080a0b3406386750216416c057819f199e048c07f410b817a10141e082cd018e150c053837306e2048c14882030c42067c2259289015d02f620283c124ee048433a87490012003c1ba933d004e017409c812302860dc414886210c3a124c1aa848f0b4e593c63c8195017a1024117810a82874c5c2028675059a031c1e09277024200240078375027202542a194d6812b04c409187490896188414883710fa61f6c82d906710c202bc02a819f0b4a07fc39f873b012a369a09cc675026f0dd407fd33306a900b601680ff0a21049e388927d025e4ccc33a8354824319d41a44115824a40c2085d21d072256c2084c0010b6e3fb2080c0f1020206fc1ef83b91d910406078941328462fd2045c30305f2022c84a40ff88a6263a078c3b905c204e414880f101fe01cc0ec82f881ff03c417c870d01fb21fc82d819681e30b3407e80f1005a1b0c4c4838923d103f607e8675044e0c5207ec3b905c2089c3368139018a19ec148844c8107150c38680831fd103ce092846509dd03c614481f30551035e1ba812f066d02c604582f881571d2439d8691181901ee055807b00be0b62055c67b072619b43a3819d001e473c011873a80f719ec33682d1098a101400f815524ae087a01fc0a7012e00fc05882a9069e0e2c055871500f6035c3ee831d032e56041c740ab8e2202aa06bc88500f6208414892332a0e21b2058c097014e00fc05880d70e2e003c078873b0e7e19ec1e280f306ae0c849dc832281e73334abe91ca81e3025c007803f08e2112421d84470d8e19c48b1949f06da118415a815d06c20ff41c4936c81af1c5c1938337064a14a403e83570d76003c13280f101ae03cc42e40f18e761cfc33d83c509e5035ead18326816300fc053809701ae1c44058927d0175035e01f9317012e11c406b80eba216441c28884531971035e04b803f05320bdc178805b0a52507c1d0403f81ba035c05583e3007d02ae04b800f13120aa41f5834f071e03ac0559475063903ae93382a504da03f201fc0d701ba029c01f870f012e1c543ee895d032e036614c812f05e100fe053809701ba1c3c38a87dd001e262438b803f0e7e0f146c88097064a5acc191403f812e02ac06e870f0e3616942f9803f095219c433582d10cf604841b283250646102c6ed810e81af037438780a7012e1c6c06b82a90e2a48dc3ff87f101b225c419240d9a46e0a447ed40d781ba1c3c05380c9913e0f8c17740a7812e101406280a705c2031c06480dd0cea0cdc069c0e906e9032638980b101765acc3ea87f70cea23bc1a440b1864e064419b40a7880a1c6c09c8097001e2624336868f0d1a19c40629317080a1c6c38b82910536029c063822122164afc362898f07120f1423083e908a61d7c06b8471046a332c807810a814f1014148800f0ce212a406280970e361c5c1c980a7088e1cfc8e791212005029e1b887d50fee1f4c833800f013a1694adf873e813b48242bb81a104c9025e14385a1013a025c05380c5016219b4338868d095240a4310829106e20f8c8c040c58cea0d3a058c0a7012e) (q (ReplayFast.packedGroup 6 0x2c0538375062a00c42d480350896571c34c8fa106a900d633a80a7062a16a431082910cea4cec1b881310fa61f6c833883910c20154a1040318cea002c1aa80350cea002c053831506ea008c2a085ad0062112c2a88fa110661a649404031804600c433a83750086114c98b8621052232e411c80d70205010e33a80a7062a4c5c288866b018e19ec17e8fa1066e112c14382390c4207c421c8cb8806b19d400580a7062a0dd4018802306aa00d433592290cf6010a01ac67506aa029c18a85d9088e117c50f85d52322034401a87a51c16010e8d88fa0806b19d4053831505c2031c17e8337052e080c0919332801700c401185d9262e374401a8043009e0494232871d0cd619c404a802f06f607c4290872d0015013e0188059044e013c06c932d00a5013e011804f00ce537c1d180310046013c03394df00b2150c13a82ef0159019e027803100b2008c254867105a2019c3f787db073a06842b8826517b2571a033c4a90ce20b44027802310c217742b8839d0fd6416c03b405385e2036499b404fa9260a44a6282d906e21f643df86a50d463f22021d3170062008c33b87190e36010c22c9493061e471c254846509ee148ca6f4043852e0e8c03383d6806b1164a3940318cee010c202804f29260a441b887d31fb20b640188023006a53442084035880a19dc073958b0da619f401a93df08ca176c4f4404fa98a1012021c6770646006c2059333050900d6a7b828480630ff433b831d0646008c3898031020a006c217840b009e4e7c20040318726010c2028393004619dc0188291280e0dc42548465043a1f4a018d4930809008e33b8031003600d4202832102aa010c011874704ba460a021c677063a0bd407380430fd21fdc1fe9124808719dc07082f5072e039c16887a50cee038418e83fd0d0a4f6201ac01b0cea01640538121062a031cb1d834f05ae0f341688397069e1fa404c4031a62e00c401a83bd008600d4018867506ea048419b8355094e03a417b80cf220d010e113820100a500d60188677064201c433b8323064a079c14240318cee1c4c01883250646102c0f3804e80634c5c01880f1013600d403f804280cf019c0748124813703c433a831506ea031c19b834f2d661f5404cc7f7042e449203fd31701e201fc01a859d01320a64154828929260a447b2409981e24c5c0338307013619c4254812f015e52fc04c409ba62e019c0978543013612a405782910c42112c2aa80a9106102be1bb87d30153419ca7783a08137026422594bd0c4102660978eb0812b115ca5e959280ff16746e884651db619ac33882df005601fc0e48439005d01fe2ce837b037a07c429c80991af1019e6e896b301d21f4c23290e90ce20b4416f839d033e00ae015846706f600ba01ac0f105f201cc13282f107ce0d6484480350fee06843f4846526825902018c019044e019c00f859d23460f8c14b803105e20bbc3e980778d5e0dc2018c01f003204bc99b883b0fba00c2033c019044e4c5c029c04500870e7c03483270076016c2a087db01d220e423285550ce2112c16f804306f610e4118403b80d20dca011c0530076019c01f801f0e8e008c00783a100ee0e8a033c03b003e1c3c3a380230032019c09d804e80cf014c1fc803b003e008c013800f00ce0e8400f874700ef085413a406785e201cc0eb826480a700ec011801900ee007c3a380191fea1c3c027403b8046009c01d80530032016403d801b00ce1c4c027407ba9a20062033c2550741014e013803b025a014c129813d04e2044c2b68d9a80a7009c01d812d00324cec1b995290fb6112c41c95330a7e010e09284650c42122c27a83090ce100ee1d18023804e0064011803b008a010c00d805929a20bc419180730e2219dcae74043804600ec022802719b2099201dc027278a20ec3ee812d003200c63578376804700642ce8747001e00c429a8f830c1a00ec22c925f2136008c0f1403b8e8e00642ce80310a6a18342d2801f0e1e0fe401d9199022e41e201fc0190b3a1d1c932403b87f21d1c00c859d006214d430685a5003e1c3c013803f00760994039832302fa1ebc0d4403b803200ec00f403f8e8e00642ce85350c1a169400f83e324f246ec14b93e500760bc2018c02700620fe400f83e3001e0d02018c0190a6a1d1c018403b886e31fa018c1f7180d006601d804304ca00c405380190e2201ec029889f21d221fc82d800f007e1d2447188eb0b4a1cfc1e281ce808700c405380190e2201ec01d805310c6003c01f854126224904021405386ea035c8f0403b803200ec033803f00a6096c00c87110062029c01d83bf00f6003c3a481e10e22227c8748541248654344718123050e169410188a50e7d014e01380190076029c12a84a3246d00ee018807b007e1d2400c80a70076009c12a83752a1a0a1c7f9403b807e096c0538031007e1d247f982870bb20064388887f106a4c5c007803b299a02ec04a805280f70064388803103220d52033cc7106c9017e638832480a70dd48218354807f00ec05380190e221c543ff834f2536006201dc019014600c6029803b014e0064a66812300be0ed4018803f08f2019c04d80bd004e0954022406780a6006405380692999017e00c805300760d24018871123fa017c1cf8547007e0bbc14b871c80bf00c401d805300321c441c5834923fa) (ReplayFast.packedGroup 6 0x10b419a8e0a8113002c0b8800b0e9a0efc213914b0859021644c800a80ff002c3a6820a80f72174419835f208501de005848f092a3e9a034cf1d09123c3a033d42b001501964dc81c680ab002c0068701009e30d46ca82c1220a364a027c00b001a1c0420d92ed215231ca021c00b0806480ca8894e90af6105c0058385027a013c021805500b6046c11d8d9480ab002c0219317070a04f4639805500be258416482c5186d017ea278e75050625fc9b4405598e632ec6e08c3b1b7a36dc16383951b46362c73a914f0385010e0058385150627d43888042809f002c1c2804f15061c44005804d870a0132027c00b070a04f41b987d30fbe013c55189fd03560a7c639404f80160dcc3ed88390fa61f7c1c2813d001a1be49c685530a7e15045428c73053e4eb445f837f0d260f6455a404d93ea010ea67959c807f002c36e814b0e9a04b44f887990fc205a44ec8380807706e44ce403980161b8480994b308ee47da019c00b08e6111462a8487030607c2018cc5503e10096012963714dd00962db802480570a9c5d4402788da3b72012c5a914b5007e0f98b0a8037003c6114019ab623e22009d3a12d39003e068909280170094005801b001e009c00980d905ea007c032905b00323dcc08a401f801e004c00d80d906e5004e015801f0036002c38a87dd0076006c005802b10fe20d443188b1004a00c413782e1262e004c02687a5223243ac1d182750b5204bc9548100806300ac013800b252a010a015c025076e009c386870f00620c6c01580188063009c01886bb0e1e1c3400d802504de4c5c0588101052251ea018c70d004a0e9c191803305f1009e007801b004a0bac013826505e2128c1db835300821c34387847505f20dd4015c749024a1c72013c00f004e0e84013801b004a002c13a812f209e02140184027803e003c01280270056016c21a904f05b100ae0138019004a1d24175801b001600ac21a926505b2049401c821e8057003c00d80d92665009e2a082eb0036002c0278fe300fd007e012801f00561d3c38784a4803f009c0128071001e002c01f801f05e20e8438791e0804f009c012874f001e017c17c830700aa1c3c06e926480bf1c34015c02500e200aa013c01b00160a24386807e801f002c388800f0e2a1f741b9801b004a01c4034400f8036002c00783f92999003e007800b00361c444448839009a009c7a3927d04e9013600d808a804f099417e83a2801f006c388800b113e419c00785a5004a00640138115013a057c38a87dd111220e41fb83e318c215d413283cf04ea068c0d2909520864d8486e90b1026210cc3db830505260dc2021c01b0646102c84a8284804f006c02f800b0e221c543ee837124fa128a007c02500361c4400588630fc2227c874800f004e1c543ee8371094649f403f40278e921cfc1e2839705a20e6400c8115257a06841e5925101560b6200dc02500f6006c012963b0016009c02c804306920c547a383548087009400d963b004e013405182fa804f019c0918025003658ec166805b060e0bc41d08419025a009c12d8c0505ee010ca2f94f710ba053416c404d804a019c00d963b059a0ffc0058059017604b4013825b077e1c543ee889f21d2013414383d91ab90136005889f21d24c6c458804d001638c2033c01b059a019200dc01b00ca019c18d8c71060d019e012807107fe019c02082f480cf002c63883211e8e0a12032c3ff005501360cc82fa8087016c29482f68063010c83c402b801641e2012c025005601341f582a900e6002c01883170e1a49f2018c019021e112c04391e10e1e00c2015c04d004a0fac00590790e1a1c3c3888317071e05dc00c40258016019c012802b01e20ffc812402b804a019c032804d001600ac144831b021e45541ab844b0e1e11d4018831480570134012800b00ce0194386871510c64554a0287ff0fa222c41e78325025a449c7e5802b06ae364410882d106020f4c1be87a501120ccc292930a804b002c026829100ee18842258295004901de033804d001603c41ff807705120a5c21840778016019c07883ff24fa0192033c01900ca013403380770e1e1c4435d829901220dc43ed8839044e24bc018409180321c4414c8291013e0a54192407fab3a0c9203bc01900161c543ee807680cf0194005812f021e112c03394c12809019e09785e280cb0194033829100fe006404f84a280ff019c03280f10945019e1ac8065009a0994005806705f203c438683230e2a50147fb82451ed21ffc3e8812907aa0df42004067801640941b8870f0faa007c3fb95230089019603282f080ab002c7658302809b006c026405388ca48a423d404d80160154026806707e2014c0f981510635014e029831680cf01341f880550e22002c03383170dae2092033c04d07e2015404b83c100161ab40f98a710629013600c80550e22002c44f871521d21f74033807f009a0c7203fcc7100a9019e02a8065801608da02ac00b00aa019417a801900ce458c048846480cf07a416c406580b2006202ac38f03e60c1a029c6d70e222092027c70d00860194144402b805609d4aa9828880871c341814035825e02da018c4650cd619c419e81250c4203cc27a92e700361202015c12f0369008e6e8812508ca00ac3358671012a00bc1bd811d037a07c43638d79001e3ec2005c0230cea)))) (q (q (ReplayFast.packedGroup 6 0x1c07c815f25c642fc76c80171f0e159424d949b1f16430c15d80028087001c0268ea9003a057ca4d8c9700863cf2026c06b02be059c7bf91091b91010e035954d058642a476c401d801615947c3401b800e550c9674009800e01cc0048045047e001c039922f00161f5413040098012003600580070d9a003497f874b044a2f1c8278af702760ee417082f2801b002c00386cd001a49441128bc6801b001c03987e30ff24222004c00b000e01cc00483d1061a4d1c2db80dd044a00341ac872b15e50036003800b0e96089438e83b9000e01cc1e883590abe55ac598867b0f0e3a9a004c00b000e01cc1ac8f59149a0024af18bb48013002c1ac8eed0e560a446608000800f002c006801b0e02010c3a683bf1fde013c004820b0e1e0e1430d849100f6187498b805d003a001c37c8041009a2b8c5c681fb0cb60a9c6c08c8d1d2e32e40b2816728d2016a027c00b00861d34105870f077e3fbc03d8007008201345718b8d172207ec0318b22809b002c021800d00361c043a6820b0e1e001c048804500821874148807b0cea14a491b804d15e607ec598404d8016003400d87010c36112c02e865b054e01a2021c00b0086001c00e804d02522a6c00d800d0e02469a026c00b0086006c003800d0e0201348d38a9a809b002c021801b070a04f400e800701220114006870104760a2c9a987db0f3605ac0358b870c46013c02a8d9c80870134005800701220114006801b0e021be430d964b00fa3ffc248870f0d8e1144021404d801619d400e800701220114006801b0e0207ec30e829100fa48dc1b886bb209a2cac01f87d2803b002c00d800d0e02547c005800700360e140338a3f0cea02440229237023601343ed886128be0074526404d8016006c1c2800700ce28fc33a92370236558c0fd8a10803b002c0038091008a003400d86f9070a16942d6956f14ad001e003870f00fe002c00385e30e221c34006801b0df20e143808a7b150601341f0812b00390136005870d00360e141378a7a800f002c00d8385001a1c040428071025e04b40458007077a01ec174804d03ea27ec62b8a050a52196c0b1404d8016006c006870100fe48fc005801b001a1c04a10883b0fba01d2003c08b010a04b4038804d0082002c00d8385001a1c0450b8a0f0a52592c02e861b00fe01ec824843f029201b40038a188117002c042874d01163fc4026c00b009a006a045c085012604b4005801b070a022c148923703f6046a049c00b001a006c3808677012653a409285430c361874225829129b1024e005801b070a1d347f889f48117002c00d800d0e021872042c00b0036003438081b080f7002c049800c80b7092c6c3403f868e002a00dc05b003601ec0428c2d00e2023c03d805b0036039401f4085810a4ccc045409183ca002a045c00b03ca01ec010808b14ae006c042813d008a16b46e6800f00f6016c52982b3011d022e005808500f6006c09e802103ca01140458dcd0b5a3364556408b8016016c03d801b027a07940228021001e10ac1598d970476022a042c091077a0212048c09100422ed402d8001012e2bb414a867d0cb60caa04bc09100f6006c52681291545024603d801b012204b408640918016016c000807b003604f4333865b1b9d022e02d801b011e2aa2042c00b00b61d340e9800080f7077c005405ba3de002a01fc2b7056500860b8800a8037002c010801b1132002200dc03f0016021400d805b0042096c3a693ab01160efc5da8b9b14c204b429492491b9100fe005808500361d34010826300b64eac12d8235007e295c761807b0bc900fe00580850036016c010825b23361d349d5808b077e00fc0a58e111721021600d802104c6096c1df804517ae00fc537401b80b60084131825b0e1a006c02280910cea025c005805b010a16943a685b7050e06e401e86c126c9021602d801b012219d40108263008a1c3412d8085012f57b452d4085801619d40108263008a47bc042825b077e00fc9e38a6a8123002c0108263008a1d349d5825b077e291401f8b94810b1b4c36a80008037002c8f7805b0e9a008413193ab0116097c12d83bf0dae006c2d4820a8037466c11a85df1316216c1e28fd927be006c7c48e2b0a5203da00dc01b2b620a1c0dc83af0d8a119a02dc02104c608d4048867b01321c3404288eb0cea016c43188b104f9021604c80850042098c12d823500161d3404d80971489026e005874d013e026c04e811a813f002c3a68b23013b1084105409b80161d3409690810415026600580990e9a026c59a933d0415026e00580990042098c3a687110136025e04b820a8137002c04c8021046a1d347f8807f267a23ac5c8409980160084131825b046a046c537871111d6226452540958cce002a048c00b0cce002c3a6820b01160084131825b2b6202440128095012e16a499e8bb4812f02e499d8044812b169c0c240919f2a3e2434e8f968117002c04585a1077e0084131874d03da41aa045c5ab0015022600590470d2a26e406f8d4701ee0b52010c00b011602241df81df265247bc0f280850e9a109c2168335039a00348ae916b06c641aca3780f51c2e07fc14394db23ae450c90e89b910fa59ac62d81c70006024415c80208123000c71f82b9091e346c9008ed68117002c333818c8113002c3a683bf084e02241d4827923de) (q (ReplayFast.packedGroup 6 0x6400f8021143a19dc013c357182a5582010c70d126e0f446c88a12803f0284a8c80ef15fd00660558087012602440028027003a006438c87170042007c719814b0035009e04880710e321c5c059401f8156021c04987170e320244002801d0042007c0364021803201c4010806d00b6033433b870d0dae020c83c803b0372048c36280af00790086a8c801a803f08d44dd801a803b021c0498091000a02ac11a8045003a01bc02780370cee02d200ec01d003e5314573401d8cee449c0f987f713e229ba00ac04f00a200da002c003010e024c0c0800501221c6438b957701a50016001818b00ca001402f864e802302648d74007804a000e003809d0006056400a80070006576408c8010802b000c0ac8119000e576400a808b0d8d0056001815b02b2018c04380d100520abc00a81010a550056001817b000d004604686c6801f04bc0044003802a003c003809d003a000c00d8073279201ac01f808f054e1c7c11980cd10e5000e013800f00220074001830d0041000e003809d000500760138007013a004400780390007011400e80470066011402380032a3229aa023c01b2a3201ba00ec01d030a011a00ecbd7003a000201cc01100720086003809d0042006c039803f807e01b4035801d803a023a01fc6dd0a82052c9e289f110621f8401f8383054e010a010c011001e011c120802100a60004a8c8bc680a7004400786db054e023c8009453289e08cc1e391531899011e003809d004229cc04792d528a6513c11980cd193d00e62d6801b00670004001c2a707a200cc0014011800e02740078027234a00e407e80112076041407d8103020201940ff896d055a3fca008c0070922004402486208023001c24b8011004e42fc24d8485018202fc06180a50566175434a80df000238bc1168b2c8073001c24b8011234a12440078027008e05fc24d8485217e322c8eb94db014a03040618fb1020e044411c82b1226e0222007c027000e027404a8071027a00e40078dcf1b2e196c08b4033a5aa514ca278c9e801f001c04e8071185a07d41538003003a4b541598a7b00663a9405d800e806729ec1e880e6804f026c003c007012a029a007c00f067e3dba003c0ff016e001c7c78fb1001e038403a9631016e3ec400795b1260e02040294007800e040c01380330022019c07a40338a4602548df4027800e040c01380b701aa000408485a5019200cc19a8f7d2cc6156c5f58e2901723aac03385db081a0042003c02701da001ca278ca6800f035401380ed056a3cfc003918906d2018404b40ed9e7e000c9fd82bf1f22018624c9630804f02dc06a8001018a3cfc0138f7d00c214242ad8e2914f2000c18f82bf27f63e4424c8493017200447bc8eab054203b410981d081ab035404a8f9081ab035408f8f930c5218ac7be87650005047e05b8a79004e37ba06ac0b701aa040c1598f3f00061a7c3168f93004e3df2070c00f255902ce0b680e0803302cc00c411d823e04743634007800e08aa090c00703dd046e003814e822f001c09f400bac52002a052c00b000e029208ac00724d9044e003949a821f0504005410d800e0bfa085c20d001504160038c968207001c8b24101800e44a207fc709001503f600382d281f3001c56940f7800e42da07ac0071d1103ce003939a81e3001c67640eb800e2cfa074c0071625039e00389f881cb001c13940e3800e3822070c0071931036e0038a8081b3001c9dd40d7a40a002a069c00719c1033e0038ad0819b001c19640cb800e2b22064c0072881031e0039320818b001c62140bd957e002a05dc007189102e60038172816f401c00540b3800e58ba058c007270902be003936e815b484c00540aba7ce002a054c90f0015029e81b800a8147001c450409f800e0f0a04ec56b0015026e2b2800a813315a400540978e16002a049c703001502463a5800a811b1bd4005408b8de6002a043c6e1001502160038b2080ff001c54c407d800e24ea039c00700e501ee0038a7680ef001c1f64075800e0d9a038c00704e101be0038a3680db001c51e406b800e28e2034c66500150196003836080c71c14005405b800e283202ac00715b9013e0038ada809b001c4bc4043800e2e0a01bc00716fd00960038386803b3284005401b800e021a00cc0072441005e003946c8023002c3338f8b000e004476c82c5058e0aec79e8ca5195e000a008c011002b002c33280388023002c0b8800b0022199c7c54011800e004495b944f00060afc79e91292c5a3792008c00b002215ac7c340118016199c0089317002e30cc00d4011801600747388025002e0db400886e12c521994382801b00321c5c9d8837b007a119c28c85be8023001c01482b1003a0db400a8e71004a005c00d93b1206a58bc16d8367217e004200ece71003a00960058007002e411c803801b00ee126c1758ca5006e009475480e300de1dac3ba80431e7a0c4c8c6808d1a95010e0059007208e126c65286652a9a0b0caac82831db100960058007200e411c24d8ca50cca1b34a4d8c971e7a553416193091db100760038017065a4ef200cc017004a006200bc0170086329200bcf87001600740af80170922126c823804d02c237240238c8b29b604f485f8111018614dc7d8806504710136003801d02be469400b8ea902de59dc6e481ff017209044fc40178016) (ReplayFast.packedGroup 5 0x2f493c810b0d92021c360809900ee003404883710fa63f643eb94890b4a000400e8f9b0b6e00c2006c0b101d602f41b880db0fb620e491f80348007000c006809f015a18741488003001a0dc43ea87f720b61f74048809f1fc2002438680a501ba1c547af80f902424222006c0070c3a042c04390a5001a44e473a86c9001202a443885a50522003c09183770fa63f64948866c801f09742cf80990122123430d400380061874003810b010e42940069139014a03cc8e1866c80071874003810b010e42940069139053a02640488c011ea21c6c30d8003000e18748b880650216021ca27800905221c34639800f00823bb403d400d8092015c008400b8c3a001c07b8005a6d2035c21e8cb9013a0012004c00b00121c4400380a5001a0194b48910f002606245a780c524cd00361ac8c170c3a01741488c0923960b041bc8bf30032300a005c0090d761c44389870f014a01cc02680850c3618742258057051e521c016807f024600940ab4009814a00bc004800b0c3a0a4405e861b001a112c1b887d90fb61efc41c802700520a9c1658359003600d403f4029800200d4562402780ce00cc32d83291fa9002601780a5002600240158027005100ae32d8042805300a432d8038804f02940178013001200dc02c80330cb619d41ac800120f23edcab0950d0246009c5a740298cb62f1a004c02f006e5a4400982b10052002402c80a51e460a9c015804306b2180a01bc013014a00dc5f58187038203c2004c02f2d22004c15880a5005200ec0048aac807702940fe803980020ca499940138052001c087864f01ae4da438c843d01ee32e4002c08728d20014133819502a6004a017c0a5005e00e40438fff0c3a4da43638291089614fc1b887db0fba20e438a8551271100e601c959d00ce0ce201cc65b161d00ce32d8ba8805f0194052810d1ec600a604e8006804f08d409a402588ca592a010c0c700f9007e2db80008007012c001401d81b2000a00cc179000500160348003000a063c0124005810e024c38c8091000a006405180e501c600749eb82e129f6244a00ec003015601dc04380930122001c00c80a3000a1c6407b818b0e2e035cb48864f0536072c02e913d052200bc08e8067057a477c16893e902360074234401980ba006200ec01d0326091c1648cac803b02ac07585a7073632f41648f608033000c0038181000a021c049871901ee05d412687172aea021c8284005810e024c04880ab046a00140899091003a0064039801f00422bdc9c48026804301cc010846315d9008638680730cee548200fc07314ae567c50840198156021c0498091000a00740899091046a))) (q (ReplayFast.packedGroup 3 0x1874a27800300020024052865b0cfa0a9c79580c50382186c779801508963e8408a40038006002438680a5000a01040654005800e0294000800901e2003430e80590782048407b86750a520014067865b24fd003600080090c3a0a4438680a506e21f6c3ee87d510721c543fb86750cee000c07880b10196036c07488ef025e5a44010802300f2186a001c61d05220dc4004870d0fba1c543e98fd9014a01dc36b87250cf61a5c34d8f4f002e19b2000c0090c3a0a4400380a50216021c364800300020374007800d06e21f4c7ec87d72912007a007c003000e042c04380a50381000600180070122002430e8291014a) (q (ReplayFast.packedGroup 1 0x19ec7d0801a8007000c1dc800a800b000c004861d05221c34052800500823bb42af8006800b000c004870d014a0f440208005000f070402a400580e6) (ReplayFast.packedGroup 0 0x4a80050006021c00080090c3a0a440528eed00e6005430d81cb0896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39010 : (runProg 6 (evenMask 217) (s39010,get4 s39010 0) p39010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h44 h46 h56 h64 h84 h90 h91 h100 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z700,Z4743,Z700,Z700⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6183,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2498,(R Z7205 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z827 1),Z4966,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1851 100),(R Z6808 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2832 56),Z7391,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4082 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1102 u30 30),Z5285,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),(R Z6922 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3117,(R (R Z7593 u28 28) u44 44),Z3117,Z3117⟩⟩,⟨⟨Z584,(R Z4519 u107 107),Z584,Z584⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5645,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2325,Z7046,Z2325,Z2325⟩,⟨Z3384,(R Z7752 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),Z4815,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,Z6713,Z1652,Z1652⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7249 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,⟨(R u27 (R u20 Z919 20) 27),Z5010,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u100 Z1867 100),(R Z6841 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2888 56),Z7442,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z436,Z4211,Z436,Z436⟩,⟨(R u7 Z1137 7),Z5520,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z6961 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,(R Z7627 u44 44),Z3231,Z3231⟩⟩,⟨⟨Z609,(R Z4570 u106 106),Z609,Z609⟩,⟨Z1476,Z5730,Z1476,Z1476⟩,⟨(R u126 Z2394 126),Z7083,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R Z7791 u44 44),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z777,(R Z4850 u107 107),Z777,Z777⟩,⟨(R u65 Z1694 65),(R Z6744 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,(R Z7288 u44 44),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z321 71),Z3947,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z980 20),Z5040,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u117 Z1914 117),Z6881,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2956 121),Z7488,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4382 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u71 Z1174 71),Z5559,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6989,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3261 u125 125),(R Z7694 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z644,(R Z4618 u107 107),Z644,Z644⟩,⟨(R u126 Z1546 126),(R Z5772 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,Z7126,Z2429,Z2429⟩,⟨Z3517,Z7848,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z799,(R Z4875 u107 107),Z799,Z799⟩,⟨Z1779,Z6782,Z1779,Z1779⟩,⟨(R u114 Z2694 114),Z7337,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4015 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1058 117),Z5246,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1952,Z6898,Z1952,Z1952⟩,⟨(R u121 Z3046 121),(R Z7561 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,(R Z4434 u107 107),Z547,Z547⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5609 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2212 u44 44),(R Z7023 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R Z7727 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z680,Z4668,Z680,Z680⟩,⟨Z1583,Z5821,Z1583,Z1583⟩,⟨(R (R Z2478 u46 46) u64 64),Z7165,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z704,Z4750,Z704,Z704⟩,⟨Z1637,Z6407,Z1637,Z1637⟩,⟨Z2502,Z7222,Z2502,Z2502⟩⟩,⟨⟨Z263,Z3841,Z263,Z263⟩,⟨(R u65 Z849 65),Z4972,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1855 100),(R Z6814 u44 44),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u117 Z2863 117),Z7400,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4090,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6927,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u122 122),(R Z7601 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z588,Z4534,Z588,Z588⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5709 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2336,Z7054,Z2336,Z2336⟩,⟨Z3390,(R Z7760 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z4819,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,Z6718,Z1656,Z1656⟩,⟨Z2619,(R (R Z7253 u28 28) u44 44),Z2619,Z2619⟩⟩,⟨⟨Z297,Z3878,Z297,Z297⟩,⟨(R u27 Z932 27),(R Z5016 u106 106),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1871,(R Z6845 u28 28),Z1871,Z1871⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7448 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u26 Z452 26),Z4223,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u7 Z1145 7),Z5541,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),Z6969,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3235 u64 64),Z7631,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z621,(R Z4584 u106 106),Z621,Z621⟩,⟨Z1487,Z5746,Z1487,Z1487⟩,⟨Z2404,Z7096,Z2404,Z2404⟩,⟨Z3452,Z7825,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z782,Z4857,Z782,Z782⟩,⟨(R Z1706 u113 113),Z6751,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2658,Z7294,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z3975,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z989 20),Z5222,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1928,Z6886,Z1928,Z1928⟩,⟨Z3018,(R Z7497 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z500,Z4391,Z500,Z500⟩,⟨Z1184,Z5570,Z1184,Z1184⟩,⟨(R u57 Z2099 57),(R Z6995 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3294 126),Z7699,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z650,Z4630,Z650,Z650⟩,⟨Z1555,(R Z5788 u106 106),Z1555,Z1555⟩,⟨Z2437,(R Z7132 u28 28),Z2437,Z2437⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z803,Z4882,Z803,Z803⟩,⟨(R Z1790 u36 36),(R Z6789 u44 44),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2761 117),Z7344,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4023,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1070,Z5266,Z1070,Z1070⟩,⟨Z1959,Z6903,Z1959,Z1959⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4442,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5616 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2287,Z7028,Z2287,Z2287⟩,⟨Z3351,(R Z7734 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z684,Z4703,Z684,Z684⟩,⟨Z1595,Z5845,Z1595,Z1595⟩,⟨Z2482,Z7172,Z2482,Z2482⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R Z4774 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1641,Z6443,Z1641,Z1641⟩,⟨Z2506,Z7227,Z2506,Z2506⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨Z864,(R Z4982 u107 107),Z864,Z864⟩,⟨(R u100 Z1859 100),(R Z6829 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2868,Z7416,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),Z4113,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1124 u118 118),Z5312,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2010 71),Z6931,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7613,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z592,Z4547,Z592,Z592⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5716 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z7068,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,(R (R Z7764 u28 28) u44 44),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z749 71),(R Z4828 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z6729,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z7258,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z306 7),Z3882,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5024 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1897 u53 53),Z6854,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7457 u44 44),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4247,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u71 Z1158 71),(R Z5546 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z6976,Z2058,Z2058⟩,⟨Z3247,(R (R Z7648 u28 28) u44 44),Z3247,Z3247⟩⟩,⟨⟨Z628,(R Z4591 u107 107),Z628,Z628⟩,⟨(R Z1497 u125 125),(R (R Z5756 u106 106) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2409,Z7104,Z2409,Z2409⟩,⟨Z3458,(R Z7829 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z788,(R Z4861 u106 106),Z788,Z788⟩,⟨(R (R Z1735 u36 36) u50 50),Z6759,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R Z2663 u113 113),Z7314,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u71 Z330 71),Z3995,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,Z5234,Z1023,Z1023⟩,⟨Z1937,Z6890,Z1937,Z1937⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7520,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z515,Z4414,Z515,Z515⟩,⟨(R u20 Z1193 20),Z5586,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7003,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3315 u120 120),Z7705,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z654,Z4644,Z654,Z654⟩,⟨(R u27 Z1560 27),(R Z5795 u107 107),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2450 u107 107),(R Z7136 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3534⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3824,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z807,Z4896,Z807,Z807⟩,⟨(R u100 Z1797 100),Z6794,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7357 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4043,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,(R Z5270 u106 106),Z1082,Z1082⟩,⟨(R Z1973 u118 118),Z6908,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3102,(R Z7584 u44 44),Z3102,Z3102⟩⟩,⟨⟨Z576,Z4462,Z576,Z576⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5623 u107 107),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z7033 u44 44),Z2310,Z2310⟩,⟨Z3359,(R Z7739 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z689,Z4730,Z689,Z689⟩,⟨Z1603,Z5963,Z1603,Z1603⟩,⟨Z2487,Z7185,Z2487,Z2487⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),Z4779,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,(R Z6551 u28 28),Z1646,Z1646⟩,⟨(R u114 Z2602 114),(R Z7244 u44 44),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u114 Z897 114),Z4990,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u100 Z1863 100),Z6836,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2881 56),(R Z7434 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4119,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1128 u118 118),Z5513,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),Z6945,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z7621,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z596,(R Z4558 u106 106),Z596,Z596⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5723 u107 107),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u126 Z2382 126),Z7075,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,(R Z7768 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z770,Z4833,Z770,Z770⟩,⟨(R u1 Z1672 1),Z6735,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z7275,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z973 20),Z5031,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1903 117),Z6867,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2942 57),Z7482,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z487 u90 90),Z4371,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u71 Z1167 71),(R Z5552 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R Z6982 u28 28),Z2071,Z2071⟩,⟨Z3257,(R Z7688 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z635,(R Z4602 u107 107),Z635,Z635⟩,⟨(R u126 Z1535 126),(R Z5763 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2423,(R Z7108 u28 28),Z2423,Z2423⟩,⟨Z3472,(R Z7838 u44 44),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z795,(R Z4868 u107 107),Z795,Z795⟩,⟨(R u114 (R u100 Z1750 100) 114),Z6764,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R u56 Z2671 56),Z7329,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z334,Z4007,Z334,Z334⟩,⟨(R Z1049 u53 53),Z5239,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1948 u46 46),Z6894,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3032 57),(R Z7526 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4426,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5603,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2204,Z7016,Z2204,Z2204⟩,⟨Z3323,Z7716,Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4655,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u27 Z1566 27),(R Z5809 u107 107),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2454,Z7156,Z2454,Z2454⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z811,Z4926,Z811,Z811⟩,⟨(R u100 Z1847 100),(R Z6802 u44 44),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u62 Z2792 62),Z7383,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4055,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1097 u30 30),(R Z5277 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,Z6918,Z1977,Z1977⟩,⟨Z3107,(R Z7589 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z580,Z4468,Z580,Z580⟩,⟨(R u27 Z1358 27),Z5630,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2320 u46 46),Z7038,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3376,(R (R Z7744 u28 28) u44 44),Z3376,Z3376⟩⟩,⟨⟨Z693,Z4738,Z693,Z693⟩,⟨Z1614,Z6103,Z1614,Z1614⟩,⟨Z2491,Z7199,Z2491,Z2491⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z701,Z4744,Z701,Z701⟩,⟨Z1633,Z6191,Z1633,Z1633⟩,⟨Z2499,Z7216,Z2499,Z2499⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z840 65),(R Z4969 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1852 100),Z6809,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2834 56),(R Z7393 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4083 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z6923,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u122 122),(R Z7594 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z585,Z4523,Z585,Z585⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z5646,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2326,Z7048,Z2326,Z2326⟩,⟨Z3385,(R Z7753 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z736 71),(R Z4816 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1653,Z6715,Z1653,Z1653⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7250 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z294,Z3875,Z294,Z294⟩,⟨(R u27 (R u20 Z922 20) 27),(R (R Z5012 u106 106) u107 107),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u100 Z1868 100),(R Z6842 u28 28),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2890 56),Z7443,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z440,(R Z4214 u106 106),Z440,Z440⟩,⟨(R u7 Z1139 7),(R Z5532 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6964,Z2030,Z2030⟩,⟨(R Z3232 u64 64),(R Z7628 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z615,(R Z4571 u106 106),Z615,Z615⟩,⟨Z1479,Z5731,Z1479,Z1479⟩,⟨(R Z2396 u106 106),Z7084,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3446,(R Z7792 u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z778,Z4851,Z778,Z778⟩,⟨(R u65 Z1698 65),Z6745,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7290,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z322 71),Z3955,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z982 20),Z5049,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1919,Z6883,Z1919,Z1919⟩,⟨(R u121 Z2957 121),Z7490,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4383 u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u71 Z1175 71),Z5564,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6990,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3263 u125 125),(R Z7695 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z646,(R Z4619 u107 107),Z646,Z646⟩,⟨(R Z1547 u90 90),(R Z5773 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2430,(R Z7128 u28 28),Z2430,Z2430⟩,⟨Z3519,(R Z7849 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z800,Z4876,Z800,Z800⟩,⟨Z1782,(R Z6783 u28 28),Z1782,Z1782⟩,⟨(R u114 (R u100 Z2695 100) 114),Z7338,(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩⟩,⟨⟨(R u7 Z339 7),Z4018,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1062 117),(R Z5258 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z6899,Z1954,Z1954⟩,⟨(R u121 Z3055 121),Z7566,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,(R Z4435 u107 107),Z548,Z548⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5610 u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2213 u44 44),Z7024,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,(R Z7728 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z681,Z4670,Z681,Z681⟩,⟨Z1588,Z5822,Z1588,Z1588⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7167 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z705,Z4770,Z705,Z705⟩,⟨Z1638,(R Z6411 u28 28),Z1638,Z1638⟩,⟨Z2503,(R Z7223 u44 44),Z2503,Z2503⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R u65 Z851 65),Z4977,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1856 100),Z6815,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u117 Z2864 117),(R Z7401 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4091,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1113,Z5297,Z1113,Z1113⟩,⟨(R u7 Z1996 7),(R Z6928 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3123 u122 122),Z7602,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z589,Z4535,Z589,Z589⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5710 u106 106),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2339,Z7057,Z2339,Z2339⟩,⟨Z3395,(R Z7761 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),Z4821,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1657,Z6719,Z1657,Z1657⟩,⟨Z2620,(R Z7254 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨(R u27 Z935 27),(R Z5019 u106 106),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1893,(R Z6846 u28 28),Z1893,Z1893⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z7449 u28 28) u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z453,Z4226,Z453,Z453⟩,⟨(R u7 Z1146 7),(R (R Z5542 u106 106) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2046 56),Z6970,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3242,Z7632,Z3242,Z3242⟩⟩,⟨⟨Z623,(R Z4586 u106 106),Z623,Z623⟩,⟨Z1490,Z5752,Z1490,Z1490⟩,⟨Z2406,(R Z7097 u28 28),Z2406,Z2406⟩,⟨Z3454,Z7826,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z783,Z4858,Z783,Z783⟩,⟨Z1712,Z6753,Z1712,Z1712⟩,⟨(R Z2660 u113 113),Z7295,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u71 Z327 71),Z3983,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u20 Z992 20) u28 28),Z5224,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1930,Z6887,Z1930,Z1930⟩,⟨(R u57 Z3019 57),Z7499,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u27 Z503 27),Z4394,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u20 Z1187 20),Z5571,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2126 121),(R Z6996 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R Z7701 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z651,Z4631,Z651,Z651⟩,⟨Z1556,(R Z5789 u107 107),Z1556,Z1556⟩,⟨Z2443,(R (R Z7133 u28 28) u44 44),Z2443,Z2443⟩,Z3530⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨Z804,Z4884,Z804,Z804⟩,⟨Z1791,Z6790,Z1791,Z1791⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7347,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4030,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1076,Z5267,Z1076,Z1076⟩,⟨Z1963,Z6905,Z1963,Z1963⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7579,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4443,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1279 121),(R Z5617 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2288 100),Z7030,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3352,(R Z7736 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z685,Z4704,Z685,Z685⟩,⟨(R Z1600 u91 91),Z5846,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2484,Z7175,Z2484,Z2484⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),(R Z4775 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1642,(R Z6495 u28 28),Z1642,Z1642⟩,⟨(R u57 Z2521 57),(R Z7238 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z271,Z3861,Z271,Z271⟩,⟨(R u26 (R u20 Z866 20) 26),Z4983,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u100 Z1860 100),Z6830,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2869,Z7418,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),Z4114,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1125 u118 118),Z5510,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),Z6932,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z3181 62),(R Z7614 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z593,Z4551,Z593,Z593⟩,⟨Z1447,(R Z5717 u107 107),Z1447,Z1447⟩,⟨(R Z2346 u125 125),Z7069,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,(R (R Z7765 u28 28) u44 44),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z751 71),(R Z4829 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z6731,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z7261 u44 44),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5027 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1899,Z6864,Z1899,Z1899⟩,⟨(R u57 Z2938 57),(R Z7470 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z462,Z4248,Z462,Z462⟩,⟨(R u71 Z1161 71),(R Z5549 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),Z6979,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3254,(R Z7650 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z629,(R Z4594 u107 107),Z629,Z629⟩,⟨(R Z1498 u125 125),(R (R Z5759 u106 106) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2411,Z7105,Z2411,Z2411⟩,⟨Z3469,Z7830,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z790,(R Z4863 u106 106),Z790,Z790⟩,⟨(R u100 Z1739 100),(R Z6760 u44 44),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2664,Z7315,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z331 71),Z3998,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1044,Z5236,Z1044,Z1044⟩,⟨Z1940,(R Z6891 u28 28),Z1940,Z1940⟩,⟨(R u57 Z3029 57),Z7521,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z520,Z4415,Z520,Z520⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5598 u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7004,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3317,Z7711,Z3317,Z3317⟩⟩,⟨⟨Z657,Z4646,Z657,Z657⟩,⟨Z1562,(R Z5797 u107 107),Z1562,Z1562⟩,⟨Z2451,(R Z7141 u44 44),Z2451,Z2451⟩,Z3563⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3825,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z808,Z4897,Z808,Z808⟩,⟨(R Z1817 u107 107),Z6795,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7365,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4044,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,(R Z5272 u106 106),Z1088,Z1088⟩,⟨(R Z1974 u118 118),Z6911,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3103,Z7586,Z3103,Z3103⟩⟩,⟨⟨Z577,Z4463,Z577,Z577⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5624 u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2316 u46 46),Z7034,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3372,(R Z7740 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z690,Z4731,Z690,Z690⟩,⟨(R Z1604 u91 91),Z5987,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2488,Z7189,Z2488,Z2488⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),Z4782,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R (R Z6555 u28 28) u44 44),Z1649,Z1649⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7246,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨(R u114 Z909 114),(R Z5002 u106 106),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u100 Z1864 100),Z6837,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u56 Z2882 56),Z7437,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4199,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,Z5514,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z6949 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),Z7624,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z597,(R Z4559 u106 106),Z597,Z597⟩,⟨(R Z1471 u30 30),(R Z5724 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2384 126),(R Z7078 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3437,(R Z7778 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,Z4836,Z771,Z771⟩,⟨(R u1 Z1675 1),Z6737,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,(R Z7283 u44 44),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z318 71),Z3895,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z974 20),Z5034,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u117 Z1905 117),Z6876,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2943 57),(R Z7483 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z488 u106 106),Z4372,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u71 Z1169 71),(R Z5554 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2074 100),Z6986,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3258 u125 125),(R Z7690 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z637,(R Z4603 u107 107),Z637,Z637⟩,⟨(R u126 Z1536 126),(R Z5766 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2425,(R Z7118 u28 28),Z2425,Z2425⟩,⟨Z3475,(R Z7844 u44 44),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z796,(R Z4869 u107 107),Z796,Z796⟩,⟨(R u114 (R u100 Z1754 100) 114),(R Z6769 u28 28),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7332,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4010 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1051,Z5240,Z1051,Z1051⟩,⟨(R Z1949 u46 46),Z6895,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R Z7527 u28 28) u44 44),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4427,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1210,Z5606,Z1210,Z1210⟩,⟨Z2207,Z7019,Z2207,Z2207⟩,⟨Z3327,Z7717,Z3327,Z3327⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4665,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u27 Z1572 27),(R Z5810 u107 107),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2463,Z7158,Z2463,Z2463⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z814 1),(R Z4927 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1848 100),Z6804,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2825,(R Z7388 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4067,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1098 u30 30),(R Z5280 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z6919,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3114,(R Z7590 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z581,(R Z4514 u106 106),Z581,Z581⟩,⟨(R u27 Z1361 27),Z5633,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2321,Z7040,Z2321,Z2321⟩,⟨Z3378,(R Z7749 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z695,Z4740,Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6119,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2493,Z7200,Z2493,Z2493⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z702,Z4746,Z702,Z702⟩,⟨Z1634,Z6247,Z1634,Z1634⟩,⟨Z2500,(R Z7217 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3839,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z843 65),(R Z4970 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1853 100),Z6811,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2851 u53 53),Z7396,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z386,(R Z4086 u107 107),Z386,Z386⟩,⟨Z1105,Z5290,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z6925,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u122 122),(R Z7595 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z586,Z4526,Z586,Z586⟩,⟨Z1439,Z5652,Z1439,Z1439⟩,⟨Z2332,(R Z7049 u44 44),Z2332,Z2332⟩,⟨Z3386,(R Z7754 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3679,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z739 71),(R Z4817 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1654,Z6716,Z1654,Z1654⟩,⟨Z2613,(R Z7251 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z295,Z3876,Z295,Z295⟩,⟨(R u20 Z924 20),(R Z5013 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1869 100),(R Z6843 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2894 56),(R Z7444 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4215 u106 106),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u7 Z1141 7),Z5534,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2033 56),Z6965,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z3233 u64 64),(R Z7629 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z618,(R Z4582 u106 106),Z618,Z618⟩,⟨Z1484,Z5736,Z1484,Z1484⟩,⟨Z2401,(R Z7085 u28 28),Z2401,Z2401⟩,⟨Z3449,Z7794,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z779,Z4852,Z779,Z779⟩,⟨(R u65 Z1700 65),Z6746,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z7292,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z3967,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z983 20),Z5050,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1924,Z6884,Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R Z4386 u107 107),Z493,Z493⟩,⟨Z1182,Z5565,Z1182,Z1182⟩,⟨(R u57 Z2091 57),Z6991,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3291 126),(R Z7696 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z647,Z4621,Z647,Z647⟩,⟨Z1553,(R Z5781 u106 106),Z1553,Z1553⟩,⟨Z2431,(R Z7130 u28 28),Z2431,Z2431⟩,⟨Z3521,(R Z7851 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z801,Z4878,Z801,Z801⟩,⟨(R Z1787 u36 36),Z6784,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2700 100),(R Z7339 u44 44),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z340 7),Z4019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u117 Z1064 117),Z5260,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,Z6900,Z1955,Z1955⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7568 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z551,Z4438,Z551,Z551⟩,⟨(R Z1232 u120 120),(R Z5612 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 Z2285 100),Z7025,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3339,(R Z7729 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z682,Z4671,Z682,Z682⟩,⟨Z1589,Z5830,Z1589,Z1589⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7168 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z707 7),Z4771,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1639,(R Z6435 u44 44),Z1639,Z1639⟩,⟨Z2504,Z7224,Z2504,Z2504⟩⟩,⟨⟨Z268,Z3858,Z268,Z268⟩,⟨(R u65 Z854 65),Z4978,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1857 100),Z6816,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u117 Z2865 117),Z7412,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4095,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6929,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7603,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z590,Z4545,Z590,Z590⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5712 u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u125 125),(R Z7058 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3413,(R Z7762 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),Z4824,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,Z6720,Z1658,Z1658⟩,⟨Z2623,(R Z7255 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z3880,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5020 u106 106),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1894 u53 53),(R Z6852 u44 44),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7450 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),Z4227,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u7 Z1148 7),(R Z5543 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u36 36),Z6973,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3245,(R Z7633 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z625,(R Z4587 u106 106),Z625,Z625⟩,⟨(R Z1495 u125 125),(R (R Z5753 u106 106) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2407,Z7100,Z2407,Z2407⟩,⟨Z3455,(R Z7827 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,(R (R Z4859 u106 106) u107 107),Z785,Z785⟩,⟨Z1730,(R Z6754 u28 28),Z1730,Z1730⟩,⟨(R Z2661 u113 113),(R Z7297 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u71 Z328 71),Z3993,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5226 u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1931,Z6888,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z7512 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u27 Z509 27),Z4402,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5579,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u121 Z2128 121),(R Z6999 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),Z7702,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z4642,Z652,Z652⟩,⟨Z1557,(R Z5791 u107 107),Z1557,Z1557⟩,⟨(R Z2448 u107 107),(R Z7134 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3531⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3822,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z805,Z4887,Z805,Z805⟩,⟨(R u100 Z1792 100),Z6791,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7348,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4031,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1077,(R (R Z5268 u106 106) u107 107),Z1077,Z1077⟩,⟨Z1965,Z6906,Z1965,Z1965⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7581,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z573,Z4450,Z573,Z573⟩,⟨(R u121 Z1280 121),(R Z5618 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z7031 u44 44),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3353,(R (R Z7737 u28 28) u44 44),Z3353,Z3353⟩⟩,⟨⟨Z686,Z4706,Z686,Z686⟩,⟨(R Z1601 u91 91),Z5852,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2485,(R Z7178 u28 28),Z2485,Z2485⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z4776,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,(R Z6519 u44 44),Z1643,Z1643⟩,⟨(R u57 Z2522 57),Z7239,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u26 (R u20 Z875 20) 26),Z4986,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u100 Z1861 100),Z6832,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2876 u120 120),Z7420,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4115,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1126 u118 118),(R Z5511 u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),Z6935,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7615,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z594,(R (R Z4554 u106 106) u107 107),Z594,Z594⟩,⟨Z1461,(R Z5718 u107 107),Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z7071,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,(R Z7766 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z758,Z4830,Z758,Z758⟩,⟨(R u1 Z1668 1),Z6733,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2635,Z7262,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z969 u91 91),(R Z5028 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1900 117),(R Z6865 u44 44),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2939 57),(R Z7479 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z467,Z4251,Z467,Z467⟩,⟨(R u71 Z1163 71),(R Z5550 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2067 100),Z6980,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3255,Z7654,Z3255,Z3255⟩⟩,⟨⟨Z631,(R Z4595 u107 107),Z631,Z631⟩,⟨(R Z1499 u125 125),(R (R Z5760 u106 106) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,Z7106,Z2412,Z2412⟩,⟨Z3470,Z7831,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z791,(R Z4866 u106 106),Z791,Z791⟩,⟨(R u114 (R u100 Z1741 100) 114),Z6761,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨(R Z2665 u113 113),(R Z7322 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u71 Z332 71),Z3999,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1046 u53 53),(R Z5237 u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1943,Z6892,Z1943,Z1943⟩,⟨(R u57 Z3030 57),(R Z7522 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4419,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1196,(R Z5599 u107 107),Z1196,Z1196⟩,⟨(R (R Z2161 u46 46) u58 58),Z7006,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,Z7713,Z3319,Z3319⟩⟩,⟨⟨Z663,Z4647,Z663,Z663⟩,⟨Z1563,(R Z5800 u107 107),Z1563,Z1563⟩,⟨(R Z2452 u107 107),Z7149,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3564⟩⟩,⟨⟨⟨Z194,Z3826,Z194,Z194⟩,⟨Z809,Z4903,Z809,Z809⟩,⟨(R u100 Z1845 100),(R Z6796 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7367,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4046,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1092,(R Z5275 u106 106),Z1092,Z1092⟩,⟨(R Z1975 u118 118),Z6914,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3105,Z7587,Z3105,Z3105⟩⟩,⟨⟨Z578,Z4466,Z578,Z578⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5625,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2318 u46 46),Z7035,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3373,(R Z7742 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z691,Z4734,Z691,Z691⟩,⟨(R Z1605 u91 91),(R Z5991 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2489,(R Z7192 u28 28),Z2489,Z2489⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),Z4783,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,(R Z6559 u28 28),Z1650,Z1650⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7247,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5003 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1865 100),Z6838,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u56 Z2884 56),Z7439,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4202,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),Z5516,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6959,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7625,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z598,(R Z4562 u106 106),Z598,Z598⟩,⟨(R (R Z1472 u25 25) u30 30),Z5725,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u126 Z2388 126),Z7080,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z7785,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z773,Z4837,Z773,Z773⟩,⟨(R u65 Z1689 65),(R Z6738 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z7285,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z319 71),Z3923,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z976 20),Z5035,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u117 Z1909 117),(R Z6878 u44 44),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2945 57),(R Z7484 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4379,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u71 Z1171 71),(R Z5557 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),Z6987,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3259 u125 125),(R Z7692 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z638,(R Z4614 u107 107),Z638,Z638⟩,⟨(R u126 Z1541 126),(R Z5767 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,Z7119,Z2426,Z2426⟩,⟨Z3510,(R Z7845 u44 44),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,(R Z4871 u107 107),Z797,Z797⟩,⟨(R u114 Z1757 114),Z6779,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u20 Z2675 20),(R Z7333 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4011 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1053 117),Z5242,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1950 u46 46),Z6896,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7529 u28 28),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4430 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1222,Z5607,Z1222,Z1222⟩,⟨Z2209,Z7020,Z2209,Z2209⟩,⟨Z3328,(R Z7723 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4666,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1581,(R Z5816 u107 107),Z1581,Z1581⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7161,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z817 1),Z4929,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1849 100),Z6805,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2830 56),Z7389,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4071,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1100 u30 30),(R Z5283 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1984 7),Z6920,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3115,(R Z7591 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z582,(R Z4515 u106 106),Z582,Z582⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z5636,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨Z2322,Z7042,Z2322,Z2322⟩,⟨Z3380,(R (R Z7750 u28 28) u44 44),Z3380,Z3380⟩⟩,⟨⟨Z696,(R Z4741 u106 106),Z696,Z696⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6131 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z7203,Z2495,Z2495⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z703,Z4749,Z703,Z703⟩,⟨Z1635,Z6271,Z1635,Z1635⟩,⟨Z2501,Z7220,Z2501,Z2501⟩⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,⟨(R u65 Z845 65),Z4971,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1854 100),Z6813,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u117 Z2862 117),Z7398,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z387,(R Z4087 u107 107),Z387,Z387⟩,⟨Z1107,Z5291,Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z6926,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u122 122),(R Z7596 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z587,Z4527,Z587,Z587⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5708 u106 106) u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2334,Z7051,Z2334,Z2334⟩,⟨Z3388,(R (R Z7759 u28 28) u44 44),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z740 71),Z4818,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1655,Z6717,Z1655,Z1655⟩,⟨Z2616,(R Z7252 u28 28),Z2616,Z2616⟩⟩,⟨⟨Z296,Z3877,Z296,Z296⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5014 u106 106),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u100 Z1870 100),(R (R Z6844 u28 28) u44 44),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u56 Z2897 56),(R Z7446 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4219 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u7 Z1143 7),Z5540,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2038 56),Z6968,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3234 u64 64),Z7630,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z620,(R Z4583 u106 106),Z620,Z620⟩,⟨Z1485,Z5745,Z1485,Z1485⟩,⟨Z2402,Z7093,Z2402,Z2402⟩,⟨Z3451,(R Z7808 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z780,Z4854,Z780,Z780⟩,⟨(R u65 Z1703 65),Z6750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7293,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z3974,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z986 20),Z5056,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1925,Z6885,Z1925,Z1925⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7496,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4387 u107 107),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u20 Z1183 20),Z5567,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2095 57),(R Z6993 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3293 126),Z7698,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z649,Z4623,Z649,Z649⟩,⟨(R u27 Z1554 27),(R Z5782 u106 106),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2435,(R Z7131 u28 28),Z2435,Z2435⟩,⟨Z3524,Z7852,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3767,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z802,Z4881,Z802,Z802⟩,⟨(R Z1788 u36 36),Z6786,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u114 (R u100 Z2706 100) 114),Z7340,(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩⟩,⟨⟨(R u7 Z341 7),Z4022,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u117 Z1067 117),Z5261,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z6901,Z1957,Z1957⟩,⟨Z3071,(R Z7574 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z557,Z4439,Z557,Z557⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5615 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u100 Z2286 100),Z7026,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3341,Z7732,Z3341,Z3341⟩⟩,⟨⟨Z683,Z4702,Z683,Z683⟩,⟨Z1594,Z5837,Z1594,Z1594⟩,⟨Z2481,Z7170,Z2481,Z2481⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z4773,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,Z6439,Z1640,Z1640⟩,⟨Z2505,Z7225,Z2505,Z2505⟩⟩,⟨⟨Z269,Z3859,Z269,Z269⟩,⟨(R Z859 u113 113),(R Z4981 u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u100 Z1858 100),Z6818,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u117 Z2866 117),(R Z7413 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4103,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1119,Z5306,Z1119,Z1119⟩,⟨(R u71 Z2007 71),Z6930,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7610,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z591,Z4546,Z591,Z591⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5715 u106 106),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2344 u125 125),Z7066,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,(R (R Z7763 u28 28) u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z748 71),Z4825,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6725,Z1659,Z1659⟩,⟨Z2625,(R Z7256 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z305 7),Z3881,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z966 u84 84),(R Z5021 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1895 u53 53),Z6853,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7451 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4235,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u7 Z1149 7),(R Z5544 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),Z6975,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3246,(R Z7647 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z626,(R Z4590 u107 107),Z626,Z626⟩,⟨(R Z1496 u125 125),(R (R Z5754 u106 106) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2408,(R Z7103 u44 44),Z2408,Z2408⟩,⟨Z3456,(R Z7828 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z787,(R Z4860 u106 106),Z787,Z787⟩,⟨(R Z1734 u36 36),Z6757,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2662 u113 113),Z7301,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u71 Z329 71),Z3994,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u20 Z995 20) u28 28),Z5233,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1936,Z6889,Z1936,Z1936⟩,⟨(R u57 Z3021 57),(R Z7518 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u27 Z512 27),Z4403,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u56 Z1191 56),Z5580,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2131 u106 106) u107 107),Z7002,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),Z7703,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,Z4643,Z653,Z653⟩,⟨(R u27 Z1558 27),(R Z5794 u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2449 u107 107),(R Z7135 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3533⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z806,Z4888,Z806,Z806⟩,⟨(R u100 Z1794 100),Z6793,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7350,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z360,Z4042,Z360,Z360⟩,⟨Z1079,(R Z5269 u106 106),Z1079,Z1079⟩,⟨(R Z1971 u118 118),(R Z6907 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7583,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z574,Z4451,Z574,Z574⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5620 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2295,(R Z7032 u44 44),Z2295,Z2295⟩,⟨Z3355,(R Z7738 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z687,Z4707,Z687,Z687⟩,⟨(R Z1602 u91 91),Z5868,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2486,Z7179,Z2486,Z2486⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z4777,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,Z6527,Z1644,Z1644⟩,⟨(R (R Z2530 u50 50) u53 53),Z7241,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩⟩,⟨⟨Z288,Z3863,Z288,Z288⟩,⟨(R u26 (R u20 Z878 20) 26),Z4989,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u100 Z1862 100),(R Z6835 u44 44),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u56 Z2879 56),Z7421,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1127 u118 118),(R Z5512 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2016 71),(R Z6936 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),Z7616,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z595,(R (R Z4555 u106 106) u107 107),Z595,Z595⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5720 u107 107),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u126 Z2377 126),(R Z7072 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,(R Z7767 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z768,Z4831,Z768,Z768⟩,⟨(R u1 Z1669 1),Z6734,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2638,(R Z7274 u44 44),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z971 20),Z5029,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1902,Z6866,Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z7481,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z477,Z4370,Z477,Z477⟩,⟨(R u71 Z1165 71),(R Z5551 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2069 100),Z6981,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3256,Z7657,Z3256,Z3256⟩⟩,⟨⟨Z632,(R Z4601 u107 107),Z632,Z632⟩,⟨(R u126 Z1530 126),(R Z5761 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,Z7107,Z2413,Z2413⟩,⟨Z3471,Z7832,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z794,(R Z4867 u106 106),Z794,Z794⟩,⟨(R u114 Z1744 114),Z6762,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2666,Z7326,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z333 71),Z4006,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1047 u53 53),(R Z5238 u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1945 u46 46),Z6893,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7523 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4425,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u56 Z1197 56),Z5600,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7013,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3321,(R Z7714 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4654,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u27 Z1564 27),(R Z5801 u107 107),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2453 u107 107),(R Z7154 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z810,Z4924,Z810,Z810⟩,⟨(R u100 Z1846 100),Z6801,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7368,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4054,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1095,(R Z5276 u106 106),Z1095,Z1095⟩,⟨(R Z1976 u118 118),Z6916,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3106,(R Z7588 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z579,Z4467,Z579,Z579⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5627,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2319 u46 46),Z7036,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3375,(R Z7743 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z692,Z4737,Z692,Z692⟩,⟨Z1606,Z6099,Z1606,Z1606⟩,⟨Z2490,(R Z7198 u44 44),Z2490,Z2490⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z4813,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,(R Z6675 u44 44),Z1651,Z1651⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7248 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨Z917,Z5004,Z917,Z917⟩,⟨(R u100 Z1866 100),(R Z6839 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u56 Z2885 56),(R Z7440 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4203,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),Z5519,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6960,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,Z7626,Z3211,Z3211⟩⟩,⟨⟨Z599,(R Z4564 u106 106),Z599,Z599⟩,⟨Z1475,Z5727,Z1475,Z1475⟩,⟨(R u126 Z2390 126),Z7082,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7789,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z774,(R Z4849 u106 106),Z774,Z774⟩,⟨(R u65 Z1692 65),Z6739,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,(R Z7287 u44 44),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z320 71),(R Z3939 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z977 20),Z5037,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u117 Z1911 117),(R Z6879 u44 44),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z7485 u44 44),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4380,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z1172 71),(R Z5558 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6988 u44 44),Z2083,Z2083⟩,⟨(R Z3260 u125 125),(R (R Z7693 u28 28) u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z641,(R Z4615 u107 107),Z641,Z641⟩,⟨(R u126 Z1542 126),(R Z5769 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2427,(R Z7124 u44 44),Z2427,Z2427⟩,⟨Z3512,Z7847,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z798,(R Z4874 u107 107),Z798,Z798⟩,⟨Z1765,Z6780,Z1765,Z1765⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7334,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4014 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u117 Z1056 117),Z5245,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,(R Z6897 u44 44),Z1951,Z1951⟩,⟨(R u121 Z3045 121),Z7559,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z546,(R Z4431 u106 106),Z546,Z546⟩,⟨(R Z1229 u84 84),(R (R Z5608 u106 106) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2210 u44 44),Z7021,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z7725,Z3333,Z3333⟩⟩,⟨⟨Z679,Z4667,Z679,Z679⟩,⟨Z1582,Z5818,Z1582,Z1582⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7163 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z823 1),Z4935,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1850 100),Z6807,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2831 56),Z7390,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1101 u30 30),(R Z5284 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),Z6921,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3116,(R Z7592 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z583,(R Z4518 u107 107),Z583,Z583⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z5637,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2323,(R Z7043 u28 28),Z2323,Z2323⟩,⟨Z3382,(R Z7751 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z699,(R Z4742 u107 107),Z699,Z699⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6155 u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2497,Z7204,Z2497,Z2497⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39010 ok39010)
