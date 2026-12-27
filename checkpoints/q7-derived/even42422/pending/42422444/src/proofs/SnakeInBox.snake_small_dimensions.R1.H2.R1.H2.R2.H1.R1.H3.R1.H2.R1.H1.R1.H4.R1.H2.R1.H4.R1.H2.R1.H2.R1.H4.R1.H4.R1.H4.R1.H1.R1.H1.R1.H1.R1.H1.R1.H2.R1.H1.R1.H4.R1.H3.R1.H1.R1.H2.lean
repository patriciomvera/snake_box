import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 1144000075715608604) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035271) (lf 1144050653250650198) (lf 128107132035271) (lf 128107132035271)) (node (lf 958547) (lf 747678904554356756) (lf 958547) (lf 958547))) (node (node (lf 1188963496839159814) (lf 16644137080) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 59926672416811) (lf 17046683732) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893198023) (lf 134700240994326) (lf 13893198023) (lf 13893198023)) (node (lf 1153055660864929980) (lf 828755800259641370) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1140957193) (lf 123151745466379) (lf 1140957193) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 13422460980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733373595) (lf 1103489672657010736) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 909831590682116158) (lf 3522845) (lf 3522845))) (node (node (lf 1677893641) (lf 1008889885857857560) (lf 1677893641) (lf 1677893641)) (node (lf 140200551866543) (lf 9150566950839874437184) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304034852) (lf 5534689831825006821388) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195211))) (node (node (node (lf 1204357) (lf 837753097467133963) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 12885426228) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 1103463281693196296) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023635) (lf 7674611227969055965204) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 13422198795) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 15435874404) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 936833392740794394) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248821441) (lf 891809487940616224) (lf 17248821441) (lf 17248821441))) (node (node (lf 936845489248239752) (lf 136347495727115) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 855785096216887446) (lf 6711590964) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690034775) (lf 114361558327376) (lf 53332690034775) (lf 53332690034775)) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305118384) (lf 1144034165542338650) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 6493929530858903093260) (lf 15503777959) (lf 15503777959)) (lf 3211609))) (node (node (node (lf 1409359877) (lf 1008892084880637963) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 136351925076026) (lf 55528894275619) (lf 55528894275619)) (node (lf 12249124497688531386436) (lf 666609718516678668) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523800679) (lf 693636808134836246) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 102261292744715) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 792723702625468452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 891813892295540772) (lf 3178765) (lf 3178765))) (node (node (lf 29139004465171) (lf 10201235480) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 9371864826031473524794) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144037465621479630) (lf 999913474338046032) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3424565)) (node (node (lf 18143888236565) (lf 981870486713958428) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 9150593979034708475980) (lf 15235342531) (lf 15235342531)) (node (lf 1941675) (lf 936825693675978764) (lf 1941675) (lf 1941675)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 13690830859) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1638500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 81372115107860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153058410180968632) (lf 7674638250666331865110) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1187979) (lf 981896874993221643) (lf 1187979) (lf 1187979)) (node (lf 105564995961004) (lf 981879283478380588) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967193) (lf 1103490771497566246) (lf 8120967193) (lf 8120967193)) (node (lf 3326229) (lf 936849888703545382) (lf 3326229) (lf 3326229))) (node (node (lf 10256524826167014998022) (lf 1143997876691959832) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244527) (lf 9372062984415078187066) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589668572) (lf 6272586614173472079880) (lf 140752589668572) (lf 140752589668572)) (lf 3473729)) (node (node (lf 990895282651873428) (lf 981870486714220572) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 112163609419908) (lf 126450683117652) (lf 112163609419908) (lf 112163609419908)) (node (lf 15906480301) (lf 7453340366678639755276) (lf 15906480301) (lf 15906480301)) (lf 3359091)))) (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 105564659515436) (lf 14966841503) (lf 14966841503)) (node (lf 114912455598217) (lf 1117012562409193562) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007715) (lf 855765297221861396) (lf 1007715) (lf 1007715))) (node (node (lf 684626317392527492) (lf 837764092583575563) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786292748) (lf 15435874390) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695943) (lf 1103478675795738646) (lf 1695943) (lf 1695943)) (node (lf 14093884496544902398014) (lf 909828290133966874) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731785) (lf 136348770959446) (lf 2214731785) (lf 2214731785)) (node (lf 12416606359) (lf 981896874993221684) (lf 12416606359) (lf 12416606359)) (node (lf 120410684874907) (lf 1103492971191943216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 1044943977549987910) (lf 3277089) (lf 3277089))) (node (node (lf 101715094462601) (lf 8265123213309972791320) (lf 101715094462601) (lf 101715094462601)) (node (lf 9371810785588751483038) (lf 13422477396) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400238713586335782) (lf 6124985642184786214924) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3391821))) (node (node (node (lf 1204359) (lf 83571944112152) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 14630469684) (lf 3422904355) (lf 3422904355)) (node (lf 13758980291) (lf 1103472077786349576) (lf 13758980291) (lf 13758980291)) (node (lf 1728691) (lf 7674638249566820237332) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 119852807651339) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 139654620758136) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322190992) (lf 134701583253536) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3252619) (lf 114361557975072) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 6346382606463792283672) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287171734) (lf 119853479051316) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451407) (lf 134705745166440) (lf 69825364451407) (lf 69825364451407)) (lf 3391789)) (node (node (lf 102814874558611) (lf 139648446742556) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620096901296) (lf 139651399532644) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500755045) (lf 6272586616372495335436) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 1144000075715018763) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 12885590080) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082885) (lf 1103478675124649996) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130791) (lf 101165136347158) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046286980775231620) (lf 105558753935371) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433771) (lf 864785693166534700) (lf 1433771) (lf 1433771)) (node (lf 7986667591) (lf 1103490771363348516) (lf 7986667591) (lf 7986667591)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 10201366552) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295844221098) (lf 102261292957754) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1144037465621381278) (lf 5460866824533992112136) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3359035)) (node (node (lf 1279039888305635348) (lf 7527109337371195686940) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55530505150531) (lf 9372062994310682837068) (lf 55530505150531) (lf 55530505150531)) (node (lf 1663147) (lf 7674584201973245181964) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 188423) (lf 1106006) (lf 188423) (lf 188423)) (node (lf 10994520702001000833034) (lf 119860458373196) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854109071898083468) (lf 792714906532446228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007725) (lf 747682203089240090) (lf 1007725) (lf 1007725))) (node (node (lf 1695889) (lf 1117004865827602443) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 9371954890327439704108) (lf 105564995944592) (lf 105564995944592)) (node (lf 1549304248956256280) (lf 1103509463195516966) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3293463) (lf 909828291207708714) (lf 3293463) (lf 3293463))) (node (node (lf 10671562903) (lf 8043645190834743672856) (lf 10671562903) (lf 10671562903)) (node (lf 11732696719620923834398) (lf 8486421113790339317824) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 1302559) (lf 1144000075715477532) (lf 1302559) (lf 1302559)) (node (lf 12027736550504384708614) (lf 1144050653250650196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2089167) (lf 6493929535256949604372) (lf 2089167) (lf 2089167)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 11543429164) (lf 53330676293661) (lf 53330676293661)) (node (lf 936859236700815496) (lf 1144037459110953056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811059) (lf 1044916484389994516) (lf 811059) (lf 811059))) (node (node (lf 900803498022609030) (lf 94563771711499) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511147) (lf 14630551642) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223437) (lf 1103490770423824406) (lf 6510223437) (lf 6510223437)) (node (lf 17114783935) (lf 7674755346455666966554) (lf 17114783935) (lf 17114783935))) (node (node (lf 5436088337) (lf 119853479051275) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 5772050484) (lf 12416508055) (lf 12416508055)) (node (lf 990912328639266970) (lf 1103509463866605616) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162407)) (node (node (lf 101165338640532) (lf 1116976278525476888) (lf 101165338640532) (lf 101165338640532)) (node (lf 175926223028256) (lf 136352864600148) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638257863) (lf 7010429357724455305228) (lf 15638257863) (lf 15638257863)) (lf 3178833))) (node (node (node (lf 1335435) (lf 774704900767711243) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 16643981364) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 1103486371437723656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958565) (lf 1044936278552674324) (lf 958565) (lf 958565))) (node (node (lf 95117487743109) (lf 139646432870411) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 981879282806980652) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 134703462531104) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 7231871364596804927524) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 9150287705672744402968) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 139646433263668) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 1103509464806129726) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522861)) (node (node (lf 120409073901723) (lf 774704903452196892) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 1117004865827668044) (lf 5033746499) (lf 5033746499)) (node (lf 136904835915977) (lf 7674539165976971395084) (lf 136904835915977) (lf 136904835915977)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 425995) (lf 9463472261) (lf 9463472261)) (node (lf 11074289796) (lf 12885721152) (lf 11074289796) (lf 11074289796)) (node (lf 121509793849541) (lf 1103492968776024076) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 90119) (lf 1008911876090232843) (lf 90119) (lf 90119)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 1103509463061299236) (lf 8120885333) (lf 8120885333)) (node (lf 3244303) (lf 7010555472807673069606) (lf 3244303) (lf 3244303))) (node (node (lf 86321931657349) (lf 774702702281457688) (lf 86321931657349) (lf 86321931657349)) (node (lf 855786745484361882) (lf 102261292974138) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338081) (lf 6493920521460625080328) (lf 6510338081) (lf 6510338081)) (lf 3506491)) (node (node (lf 86322065875085) (lf 900825489059872796) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 136347495612500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 893029) (lf 7305676342096147333132) (lf 893029) (lf 893029)) (lf 3457383))) (node (node (node (lf 1237127) (lf 15033171979) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 136353133035596) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 909808496441638932) (lf 6376005711) (lf 6376005711)) (node (lf 2105565) (lf 891797393312579610) (lf 2105565) (lf 2105565))) (node (node (lf 1302663) (lf 119852807913483) (lf 1302663) (lf 1302663)) (node (lf 1532083) (lf 9372062976718496792620) (lf 1532083) (lf 1532083)) (node (lf 12765696389844703002650) (lf 1103489672254357546) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244315) (lf 882806693846089776) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 1008916277895102488) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405471) (lf 1035933474257272896) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859779) (lf 7010555456314998652936) (lf 1859779) (lf 1859779)) (lf 3342661)) (node (node (lf 6375612447) (lf 1035913683047989276) (lf 6375612447) (lf 6375612447)) (node (lf 127007083520195) (lf 123152013983830) (lf 127007083520195) (lf 127007083520195)) (node (lf 139653413453998) (lf 693635708623208468) (lf 139653413453998) (lf 139653413453998)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 126455380754476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044949476249731208) (lf 9372063008604333998182) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007267) (lf 7674584206371291693076) (lf 2007267) (lf 2007267))) (node (node (lf 352267) (lf 1116987273641295883) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 15033204832) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573321) (lf 765696606900404250) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249067233) (lf 936839987327189024) (lf 17249067233) (lf 17249067233))) (node (node (lf 14026940557) (lf 1117015860944044039) (lf 14026940557) (lf 14026940557)) (node (lf 12013854871) (lf 136347495596084) (lf 12013854871) (lf 12013854871)) (node (lf 15101305037) (lf 134703463465030) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 50031738724379) (lf 105563585773596) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 13422592086) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007367) (lf 7674512144379207122956) (lf 15504007367) (lf 15504007367)) (lf 3342673))) (node (node (node (lf 1597603) (lf 918820090991050763) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 12482953274) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1103496267042521096) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 102260219002891) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 7527109346167288709164) (lf 4228243499) (lf 4228243499)) (node (lf 119860928987282) (lf 134705073340448) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227913) (lf 7010555471708161441828) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 918836584202731578) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862863) (lf 1103503967784779846) (lf 140202833862863) (lf 140202833862863)) (lf 3260721)) (node (node (lf 8043618172539944263818) (lf 9150359765465805717532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 1117004865827684428) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093896) (lf 792710503452639244) (lf 136355080093896) (lf 136355080093896)) (lf 3244383))) (node (node (node (lf 10000375941) (lf 12886007872) (lf 10000375941) (lf 10000375941)) (node (lf 1324083581831888902) (lf 1638484) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 130306155323533) (lf 1103509461450686476) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153058410315284712) (lf 828753600967917590) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 385055) (lf 112163608428551) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 1144008871808499756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120885273) (lf 134702523793446) (lf 8120885273) (lf 8120885273)) (node (lf 3178773) (lf 855785095410728998) (lf 3178773) (lf 3178773))) (node (node (lf 83572884127876) (lf 774702705502683160) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953559213) (lf 9371927876426256826426) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212113) (lf 675614713043927048) (lf 123710025212113) (lf 123710025212113)) (lf 3309887)) (node (node (lf 103914386137229) (lf 918820091528314908) (lf 103914386137229) (lf 103914386137229)) (node (lf 112163609419970) (lf 1117012562409111636) (lf 112163609419970) (lf 112163609419970)) (node (lf 7315693613) (lf 7453277316283856453644) (lf 7315693613) (lf 7315693613)) (lf 3408241))) (node (node (node (lf 9739988966106397196292) (lf 15435874315) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6862972516324592599178) (lf 15033172052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 936830094608564244) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 6272640667264605274138) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 9328951380) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1116994970222805044) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350227) (lf 1103503965905731626) (lf 122610379350227) (lf 122610379350227)) (node (lf 3391773) (lf 999900284157935664) (lf 3391773) (lf 3391773))) (node (node (lf 2214797335) (lf 83569595285528) (lf 2214797335) (lf 2214797335)) (node (lf 17114341567) (lf 105559827857472) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280644) (lf 891813890416492552) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743)) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 136347495727190) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317388120144) (lf 7305604288900155785236) (lf 202317388120144) (lf 202317388120144)) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 9372062967922403770396) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614601) (lf 1008926170010091610) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007735) (lf 765693303332274196) (lf 1007735) (lf 1007735))) (node (node (lf 110510650499205) (lf 17046757502) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 14630469718) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1103472078725873686) (lf 14966972619) (lf 14966972619)) (node (lf 2089087) (lf 7010528444612839030810) (lf 2089087) (lf 2089087))) (node (node (lf 2214731789) (lf 123154631229526) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461588500) (lf 13422477364) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066955) (lf 882802292242808880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 891820490707484740) (lf 3178785) (lf 3178785))) (node (node (lf 2214797321) (lf 83569595301912) (lf 2214797321) (lf 2214797321)) (node (lf 140200551866527) (lf 1035933474257403968) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 1335429) (lf 864774695634010123) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 13690830900) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 1103464381204840456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 828759098391920660) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 112155286732811) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 16643981412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322191048) (lf 1103509462390210586) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1157564758855778496) (lf 936845484885409824) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1204243) (lf 139646433263627) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270054) (lf 126450683002932) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701915) (lf 122058139672670) (lf 69825498701915) (lf 69825498701915)) (lf 3260715)) (node (node (lf 87421711769747) (lf 123155772080156) (lf 87421711769747) (lf 87421711769747)) (node (lf 1153027620231151800) (lf 1117015866312949856) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076843046387410583718) (lf 7453160222693544607756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227993))) (node (node (node (lf 2483101701) (lf 85768618082315) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 139650460008506) (lf 29140078338053) (lf 29140078338053)) (node (lf 12249124497688531386380) (lf 1103463281961631756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523800663) (lf 6272586621870053474326) (lf 8523800663) (lf 8523800663))) (node (node (lf 7526974222789667537028) (lf 1116994970222805003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450159) (lf 9371783753541599313964) (lf 1450159) (lf 1450159)) (node (lf 5839151175) (lf 134702523777060) (lf 5839151175) (lf 5839151175)) (node (lf 3195149) (lf 999900283352629284) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 10201251864) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276699) (lf 102260353433658) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 1103503968455868496) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473717)) (node (node (lf 18143888236557) (lf 85768618278940) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1117004865827799116) (lf 14161633475) (lf 14161633475)) (node (lf 15906463915) (lf 6272631652368769122316) (lf 15906463915) (lf 15906463915)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 1106004) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 16644636792) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1103472078591655956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1040507) (lf 936849887629803542) (lf 1040507) (lf 1040507))) (node (node (lf 1187975) (lf 1008918473160097803) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 9150566939844758159404) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549291054145634328) (lf 1103492970520854566) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391))) (node (node (lf 84023517438318590189256710) (lf 837753099212242968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956091) (lf 918844288031883328) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564942032) (lf 7453178234893030866952) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506497)) (node (node (lf 990895282651873420) (lf 1008892084881096732) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 136347495727188) (lf 1630279) (lf 1630279)) (node (lf 2089191) (lf 7453376395475658784780) (lf 2089191) (lf 2089191)) (lf 3391859)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 18143888220177) (lf 13423181868) (lf 18143888220177) (lf 18143888220177)) (node (lf 128106595131529) (lf 1144034160576069722) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007699) (lf 882786895388737556) (lf 1007699) (lf 1007699))) (node (node (lf 7379382255801213173892) (lf 864785690750451723) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532857727317475340) (lf 16643981398) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827023) (lf 134702523662358) (lf 1827023) (lf 1827023)) (node (lf 17249067231) (lf 999900282681540634) (lf 17249067231) (lf 17249067231))) (node (node (lf 3288473609) (lf 139646433148939) (lf 3288473609) (lf 3288473609)) (node (lf 12819308711) (lf 1008918473160097844) (lf 12819308711) (lf 12819308711)) (node (lf 999920078253867210) (lf 1103496269726875696) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326241) (lf 999910180299456586) (lf 3326241) (lf 3326241))) (node (node (lf 101715094446217) (lf 9371927857734559154200) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 119860189937748) (lf 1581121) (lf 1581121)) (node (lf 15638257891) (lf 6272559594774731063308) (lf 15638257891) (lf 15638257891)) (lf 3457357))) (node (node (node (lf 1335431) (lf 1116976279532273688) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 15033172020) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 1103473177297993736) (lf 14698520779) (lf 14698520779)) (node (lf 1108019663920054450) (lf 882806691967041556) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81000833945388945089052676) (lf 6711312395) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 837764092583641132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322158224) (lf 134701985955872) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 127555697704992) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 702645110390882328) (lf 10134659219) (lf 10134659219)) (node (lf 1107989973884518550) (lf 1035947767908483124) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 105785658228184424664186958) (lf 127555697860712) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3440941)) (node (node (lf 120407060603027) (lf 774704901304713244) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 1144050658216755320) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 7231817308207136849932) (lf 8121032807) (lf 8121032807)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 11543830572) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 12885606464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121510062301387) (lf 134702523580428) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040055) (lf 855766396733489174) (lf 2040055) (lf 2040055))) (node (node (lf 139275) (lf 105558888153099) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 9150449846254446313516) (lf 12819226791) (lf 12819226791)) (node (lf 5839052823) (lf 1103492970386636836) (lf 5839052823) (lf 5839052823)) (node (lf 3326221) (lf 8560289139485441769508) (lf 3326221) (lf 3326221))) (node (node (lf 46732801122309) (lf 126454038577176) (lf 46732801122309) (lf 46732801122309)) (node (lf 855787295844221082) (lf 1116994970223018042) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144036915530023070) (lf 6493884492663606050824) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391803)) (node (node (lf 1279039888305635340) (lf 8043618171436002656284) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042086981) (lf 123151745466452) (lf 55531042086981) (lf 55531042086981)) (node (lf 15235375275) (lf 828753600296828940) (lf 15235375275) (lf 15235375275)) (lf 3457381))) (node (node (node (lf 319495) (lf 704523) (lf 319495) (lf 319495)) (node (lf 10994520702000933650442) (lf 123158993305676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 134702523645972) (lf 1695823) (lf 1695823)) (node (lf 208915397509228) (lf 765696601867157530) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1302667) (lf 1144026463994478603) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1116987273641754668) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1103478677137915946) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 936849888971980842) (lf 3326231) (lf 3326231))) (node (node (lf 10671546515) (lf 109961364013080) (lf 10671546515) (lf 10671546515)) (node (lf 11732696719070832476190) (lf 9150503900445091135552) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6778806339) (lf 6494001586253917896712) (lf 6778806339) (lf 6778806339)) (lf 3195205)) (node (node (lf 2214846491) (lf 981870486714236956) (lf 2214846491) (lf 2214846491)) (node (lf 12027736550504854511622) (lf 119853479051350) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2089135) (lf 828744804740546580) (lf 2089135) (lf 2089135)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 53330676293657) (lf 119858310889516) (lf 53330676293657) (lf 53330676293657)) (node (lf 8560226109437932765320) (lf 9371981940512506298464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 679987) (lf 6493992585651732906004) (lf 679987) (lf 679987))) (node (node (lf 1138699) (lf 981879282806915083) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 126458467762266) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 909809595953266710) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114587327) (lf 8191264180520473935898) (lf 17114587327) (lf 17114587327))) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 119852807913524) (lf 16577405095) (lf 16577405095)) (node (lf 15101305051) (lf 1044931878828441648) (lf 15101305051) (lf 15101305051)) (lf 3211559)) (node (node (lf 101165338640520) (lf 1143997876692353048) (lf 101165338640520) (lf 101165338640520)) (node (lf 1441187619047604256) (lf 139651399532628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15638257831) (lf 7231790286609372577804) (lf 15638257831) (lf 15638257831)) (lf 3211601))) (node (node (node (lf 1597579) (lf 85765396856843) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 17046683700) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (node (lf 958549) (lf 7674701299961603538964) (lf 958549) (lf 958549))) (node (node (lf 95118293082253) (lf 864793387331960843) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 94564711301164) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 111058526748704) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 7231889378995314442276) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 9371648634557661675544) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261784) (lf 1117019159478976564) (lf 136352328261784) (lf 136352328261784)) (node (lf 123710025195727) (lf 1103490773510832196) (lf 123710025195727) (lf 123710025195727)) (lf 3178801)) (node (node (lf 120409073868947) (lf 8043555121041219354652) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644359235) (lf 1144026463994544204) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093896) (lf 738667307118886924) (lf 136355080093896) (lf 136355080093896)) (lf 3539291))) (node (node (node (lf 10000343173) (lf 12483354682) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 126456722931776) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 909804098797781004) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 7231862349700968775702) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 253963) (lf 105559827677195) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 94563772039212) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167513) (lf 1103475378334548006) (lf 5839167513) (lf 5839167513)) (node (lf 3260687) (lf 7231916401692590342182) (lf 3260687) (lf 3260687))) (node (node (lf 702645114753925252) (lf 7084324427007554584600) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559227) (lf 1116994970223034426) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 828743704423596040) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 103914386186389) (lf 8043645193033766928412) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565911115702276) (lf 139646433149012) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 893005) (lf 7453250294686092181516) (lf 893005) (lf 893005)) (lf 3309929))) (node (node (node (lf 1368199) (lf 1106020) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 139651667968076) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 1103492969312894996) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 909811792090497050) (lf 2105533) (lf 2105533))) (node (node (lf 1433735) (lf 123151745449995) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 918836583665713204) (lf 1466531) (lf 1466531)) (node (lf 12765696389844702937114) (lf 1103490771766001706) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 891813893100847152) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 1144024266716463128) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117051) (lf 1116998268757901376) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859747) (lf 7231916385199915925512) (lf 1859747) (lf 1859747)) (lf 3162439)) (node (node (lf 2080595991) (lf 1116978477548617756) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 1035951066443415638) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315726385) (lf 6051225691885624573972) (lf 7315726385) (lf 7315726385)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10200743947) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 136350985551916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 134701315481638) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 6494001592850987663380) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 1144008871808172043) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556937) (lf 765696607303057434) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249067201) (lf 101166478606368) (lf 17249067201) (lf 17249067201))) (node (node (lf 11879456905) (lf 1117015860944044043) (lf 11879456905) (lf 11879456905)) (node (lf 12819161239) (lf 139646433132596) (lf 12819161239) (lf 12819161239)) (node (lf 15101304989) (lf 134703731900490) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 50031738740763) (lf 112160655638556) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744817) (lf 136352864600150) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007335) (lf 8191020978444014092300) (lf 15504007335) (lf 15504007335)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 85767544340491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 119859250413626) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 999873891919446024) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 7674755343157132083220) (lf 8523817079) (lf 8523817079))) (node (node (lf 112710479093893) (lf 102263910203450) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 837764094328520748) (lf 4228243495) (lf 4228243495)) (node (lf 5704933445) (lf 134705744511008) (lf 5704933445) (lf 5704933445)) (node (lf 3260681) (lf 7231916400593078714404) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 8265060181606887161914) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 1103509465343000646) (lf 140202833862815) (lf 140202833862815)) (lf 3309873)) (node (node (lf 8043618171440365453450) (lf 9371720694350722990108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235326147) (lf 1144026463994560588) (lf 15235326147) (lf 15235326147)) (node (lf 16644907208) (lf 882782497342226444) (lf 16644907208) (lf 16644907208)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 12885426187) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1638486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 1103464382010146836) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445854497302812360888) (lf 828759098526138390) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 647199) (lf 13422460935) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 94564711579692) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967253) (lf 101166210834470) (lf 8120967253) (lf 8120967253)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157))) (node (node (lf 85771907383428) (lf 9371720692151699734552) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 9150593969139103825978) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 6493929528659879837704) (lf 141302345490641) (lf 141302345490641)) (lf 3350935)) (node (node (lf 121506572181645) (lf 8043699236229295472668) (lf 121506572181645) (lf 121506572181645)) (node (lf 918844288368394372) (lf 123152013983828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315497005) (lf 891813890684928012) (lf 7315497005) (lf 7315497005)) (lf 3457393))) (node (node (node (lf 9739988966106397196292) (lf 15436177510) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 819284) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1103503964429336596) (lf 14027448519) (lf 14027448519)) (node (lf 1941725) (lf 828753601236353050) (lf 1941725) (lf 1941725))) (node (node (lf 1695919) (lf 136347495596043) (lf 1695919) (lf 1695919)) (node (lf 29140480991253) (lf 105558753935412) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350219) (lf 1103509463463952426) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440925) (lf 1044936280431722544) (lf 3440925) (lf 3440925))) (node (node (lf 1677910025) (lf 1116976278525345816) (lf 1677910025) (lf 1677910025)) (node (lf 12819325103) (lf 1144019866924793920) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 936849886690279432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511)) (node (node (lf 6375596055) (lf 1008892085149630492) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614661) (lf 139646433263702) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317388120112) (lf 7453178241490100633620) (lf 202317388120112) (lf 202317388120112)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 11543150636) (lf 12819095703) (lf 12819095703)) (node (lf 128106595147913) (lf 8486511200076538052698) (lf 128106595147913) (lf 128106595147913)) (node (lf 974947) (lf 792714901499150356) (lf 974947) (lf 974947))) (node (node (lf 110511187370117) (lf 17046683659) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 15033172054) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 1103473178237517846) (lf 1695947) (lf 1695947)) (node (lf 1720444884832141406) (lf 7674611231267590848538) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 3288473613) (lf 6711590923) (lf 3288473613) (lf 3288473613)) (node (lf 12819308723) (lf 112155823800372) (lf 12819308723) (lf 12819308723)) (node (lf 122610245066907) (lf 1103490772168654896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 909835988728627270) (lf 3211553) (lf 3211553))) (node (node (lf 84122774184073) (lf 1116976278525362200) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 1116998268758032448) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 666609712812425228) (lf 57731273252903) (lf 57731273252903)) (lf 3342667))) (node (node (node (lf 1597573) (lf 83571944095768) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 688180) (lf 2886000675) (lf 2886000675)) (node (lf 13893214411) (lf 1103466580228128776) (lf 13893214411) (lf 13893214411)) (node (lf 1859795) (lf 7231916391796985692180) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 5637570571) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 17046683748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8265082710607389065360) (lf 134701180551200) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 108863999754272) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 1144050653250650123) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270038) (lf 136347495612468) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825498701911) (lf 134705074077790) (lf 69825498701911) (lf 69825498701911)) (lf 3309867)) (node (node (lf 102815008792731) (lf 10469802012) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231151792) (lf 1144037464077221984) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1908841) (lf 6051225687487578062860) (lf 1908841) (lf 1908841)) (lf 3277145))) (node (node (node (lf 4630585349) (lf 1116978477548142603) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 13423345728) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124496039062568972) (lf 666609718919331852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986798679) (lf 7010456384819777716246) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046280383705464964) (lf 1144016568389681163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8043645201829859950636) (lf 11745452199) (lf 11745452199)) (node (lf 6376054855) (lf 1103486373316771876) (lf 6376054855) (lf 6376054855)) (node (lf 3244301) (lf 1044936279626416164) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 119856968712216) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 981886979388637242) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479582) (lf 1103509466014089296) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3506485)) (node (node (lf 15944730714125) (lf 1116978477548339228) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1144026463994675276) (lf 15235375299) (lf 15235375299)) (node (lf 1859787) (lf 7231862344203410636812) (lf 1859787) (lf 1859787)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 688139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 13690896460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 1103473178103300116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007707) (lf 8560289131788860375062) (lf 1007707) (lf 1007707))) (node (node (lf 1302673) (lf 112156897542155) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1008900881242652716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248285167640) (lf 1103496269055787046) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3227927) (lf 1044936279760633894) (lf 3227927) (lf 3227927))) (node (node (lf 10256777031044749778950) (lf 837753099346460696) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 69823350956063) (lf 981894682815184960) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752589668560) (lf 101164196823048) (lf 140752589668560) (lf 140752589668560)) (lf 3522881)) (node (node (lf 8117414155484147122316) (lf 85768618541084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027664488512300269574) (lf 139646433263700) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892559) (lf 8191264172823892541452) (lf 1892559) (lf 1892559)) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 35736342732825) (lf 112161729380396) (lf 35736342732825) (lf 35736342732825)) (node (lf 128107132035209) (lf 9371981937213971415130) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007667) (lf 891794094777696276) (lf 1007667) (lf 1007667))) (node (node (lf 900799099506311300) (lf 918828887084204043) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 17046683734) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 1103486372377247766) (lf 1712209) (lf 1712209)) (node (lf 17249067199) (lf 7453340374375221149722) (lf 17249067199) (lf 17249067199))) (node (node (lf 5435957257) (lf 1008926169741606923) (lf 5435957257) (lf 5435957257)) (node (lf 12819308695) (lf 112156897542196) (lf 12819308695) (lf 12819308695)) (node (lf 999920078253867162) (lf 936845487771353136) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 1044946176573243466) (lf 3195173) (lf 3195173))) (node (node (lf 828746454143238280) (lf 9150593950447406153752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356162593) (lf 123158724870228) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 6493920523659648335884) (lf 128108608643271) (lf 128108608643271)) (lf 3490125))) (node (node (node (lf 1597575) (lf 10470088732) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 819252) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 1103478674856214536) (lf 14698537163) (lf 14698537163)) (node (lf 2007157) (lf 936849887495585812) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 136347495333899) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 918828887084269612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229187940496) (lf 16443179040) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 8264843990133075312664) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 1117012562409111604) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 1103489673596534846) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457325)) (node (node (lf 120409073885339) (lf 7084324429206577840156) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 112155958083660) (lf 4765294659) (lf 4765294659)) (node (lf 8121032805) (lf 7305604284502109274124) (lf 8121032805) (lf 8121032805)) (lf 3440987))) (node (node (node (lf 4630683653) (lf 11543085067) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 119859653066816) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 1103489670241091596) (lf 130306155323595) (lf 130306155323595)) (node (lf 2089207) (lf 936831191234117654) (lf 2089207) (lf 2089207))) (node (node (lf 385041) (lf 981890277923356683) (lf 385041) (lf 385041)) (node (lf 1433767) (lf 918828887621337132) (lf 1433767) (lf 1433767)) (node (lf 52232641372183) (lf 1103496268921569316) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 828755801064947750) (lf 3162383) (lf 3162383))) (node (node (lf 83418980732527781374738436) (lf 136349643374616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844155546) (lf 1144016568389894202) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 1279038238836817932) (lf 837755299309240348) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953868503918561476612) (lf 6711590996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 129757540335786) (lf 828755799320117260) (lf 129757540335786) (lf 129757540335786)) (lf 3506533))) (node (node (node (lf 581639) (lf 1138774) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 13691027532) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 1103489670777962516) (lf 5436465227) (lf 5436465227)) (node (lf 2105589) (lf 855768595756744730) (lf 2105589) (lf 2105589))) (node (node (lf 1433739) (lf 5772050443) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 1144008871808630828) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 134702523826218) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 999900283755282474) (lf 3162395) (lf 3162395))) (node (node (lf 711652314142883974) (lf 109961364029464) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575611) (lf 9371864829330008408128) (lf 12953575611) (lf 12953575611)) (node (lf 1892579) (lf 828753600028393480) (lf 1892579) (lf 1892579)) (lf 3227973)) (node (node (lf 2214846487) (lf 1008892084881113116) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 1035947767908483158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114652879) (lf 7674521155976508391444) (lf 17114652879) (lf 17114652879)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 1105931) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 123156845821996) (lf 53330676293649) (lf 53330676293649)) (node (lf 1044945627757707400) (lf 9372063005305799114848) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 111830139851395718072385586) (lf 828752501322055700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 106507) (lf 1008900880973791243) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 136354072559706) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 1103503964563554326) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153061708849987774) (lf 792723697592205344) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 9731940489) (lf 1144034160575987723) (lf 9731940489) (lf 9731940489)) (node (lf 16577405079) (lf 123151745450036) (lf 16577405079) (lf 16577405079)) (node (lf 14832853197) (lf 134703329247300) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 101165338624136) (lf 94568469331996) (lf 101165338624136) (lf 101165338624136)) (node (lf 175926222913568) (lf 119860189937750) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288199) (lf 7305577262904345001996) (lf 135805324288199) (lf 135805324288199)) (lf 3244369))) (node (node (node (lf 1335443) (lf 837755296490422283) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 112162668904506) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1103490769484300296) (lf 44535388921925) (lf 44535388921925)) (node (lf 958517) (lf 7453367392674450538516) (lf 958517) (lf 958517))) (node (node (lf 112710479126669) (lf 109963645501451) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 1035922479140732972) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 134703730999328) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 7674611236765148987428) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 109963645714490) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 1103496271069052996) (lf 140202833862875) (lf 140202833862875)) (lf 3211569)) (node (node (lf 6862900449933387776138) (lf 8264916049926136627228) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 1008918473160179788) (lf 13356277955) (lf 13356277955)) (node (lf 16644907238) (lf 747674506507845644) (lf 16644907238) (lf 16644907238)) (lf 3162463))) (node (node (node (lf 11074084997) (lf 12482723851) (lf 11074084997) (lf 11074084997)) (node (lf 11544076420) (lf 136352327729216) (lf 11544076420) (lf 11544076420)) (node (lf 114912724033677) (lf 936825696159399948) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905775456441) (lf 7674584207470803320854) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 385035) (lf 1116998268757737483) (lf 385035) (lf 385035)) (node (lf 4362477615) (lf 94564711563308) (lf 4362477615) (lf 4362477615)) (node (lf 8120967255) (lf 1103478676869480486) (lf 8120967255) (lf 8120967255)) (node (lf 3293455) (lf 7305703377987562766374) (lf 3293455) (lf 3293455))) (node (node (lf 702645114753925252) (lf 774702704428941336) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107373) (lf 981886980059775034) (lf 12685107373) (lf 12685107373)) (node (lf 6510223393) (lf 7674512142180183867400) (lf 6510223393) (lf 6510223393)) (lf 3244351)) (node (node (lf 103914386186381) (lf 9150449837458353291292) (lf 103914386186381) (lf 103914386186381)) (node (lf 112713432342723) (lf 119853479051348) (lf 112713432342723) (lf 112713432342723)) (node (lf 892973) (lf 8191120057635816423436) (lf 892973) (lf 892973)) (lf 3285391))) (node (node (node (lf 1630343) (lf 819211) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 704596) (lf 12550791339) (lf 12550791339)) (node (lf 6375989323) (lf 936830094205911060) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 936833390257373210) (lf 2007277) (lf 2007277))) (node (node (lf 1695879) (lf 123154631229524) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 102260219002932) (lf 1466515) (lf 1466515)) (node (lf 12765696388194831515674) (lf 1103492970789290026) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326235) (lf 909828291610361904) (lf 3326235) (lf 3326235))) (node (node (lf 1677910037) (lf 83568655761432) (lf 1677910037) (lf 1677910037)) (node (lf 12953575599) (lf 1144019866924777536) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 7305703361494888349704) (lf 55531981545509) (lf 55531981545509)) (lf 3211591)) (node (node (lf 4228112411) (lf 981870487385358364) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 1117015860944044118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315529777) (lf 6125012668180596998164) (lf 7315529777) (lf 7315529777)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 10201686040) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 139649520484396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 50033081294923) (lf 16443179131) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 828753600833699860) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 102258474123275) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 136354475212896) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724066449) (lf 909811794976522266) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249018081) (lf 999892582073188384) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940553) (lf 1117015862219309152) (lf 14026940553) (lf 14026940553)) (node (lf 16577454231) (lf 119852807929908) (lf 16577454231) (lf 16577454231)) (node (lf 14832738461) (lf 111063023444042) (lf 14832738461) (lf 14832738461)) (lf 3162411)) (node (node (lf 85231410240267290920763402) (lf 10469670940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 139651399532630) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577781959) (lf 8559955859918876213260) (lf 16577781959) (lf 16577781959)) (lf 3490133))) (node (node (node (lf 1089541) (lf 85767678558219) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 123157785346106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1103503963624030216) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 8191291198819703324692) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 102260353220619) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 5704933397) (lf 1103473179177041956) (lf 5704933397) (lf 5704933397)) (node (lf 3293449) (lf 7305703376888051138596) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 13423018008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 918836585276473402) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612367) (lf 1103496271471706186) (lf 140202699612367) (lf 140202699612367)) (lf 3375413)) (node (node (lf 8043618172539877081226) (lf 918820090991247388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 981896875664425036) (lf 13624729795) (lf 13624729795)) (node (lf 1941731) (lf 891789696731185164) (lf 1941731) (lf 1941731)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 1638535) (lf 13221601413) (lf 13221601413)) (node (lf 1324114368157466630) (lf 14631370842) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886822541) (lf 1103466581033435156) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315284664) (lf 7231916392896497319958) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 647215) (lf 112155823800331) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 1116987273641639980) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510256153) (lf 1103486373450989606) (lf 6510256153) (lf 6510256153)) (node (lf 3227925) (lf 891813892429758502) (lf 3227925) (lf 3227925))) (node (node (lf 85772108734596) (lf 83569595023384) (lf 85772108734596) (lf 85772108734596)) (node (lf 12684992669) (lf 1116994970223149114) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 828744803935240200) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408193)) (node (node (lf 846763051944411276) (lf 9150503880653881835548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 109964384813188) (lf 1117015860944044116) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941709) (lf 909828289194442764) (lf 1941709) (lf 1941709)) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 16644104312) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 15435874388) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1103509461987557396) (lf 14966989007) (lf 14966989007)) (node (lf 1941693) (lf 7453232287984164061210) (lf 1941693) (lf 1941693))) (node (node (lf 7600842271574581133446) (lf 136348770959444) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703204) (lf 981890277923356724) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610379350171) (lf 134702523875376) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473693) (lf 8560289146082511536176) (lf 3473693) (lf 3473693))) (node (node (lf 18143619751945) (lf 1143997876692221976) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325087) (lf 981890278594658368) (lf 12819325087) (lf 12819325087)) (node (lf 107598678058756990325784612) (lf 999900281473581064) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342663)) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 128106595147973) (lf 1117019159478976598) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317387923504) (lf 7674539170375017906196) (lf 202317387923504) (lf 202317387923504)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 102266124582956) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035269) (lf 1035947767908565082) (lf 128107132035269) (lf 128107132035269)) (node (lf 974899) (lf 101165002129428) (lf 974899) (lf 974899))) (node (node (lf 110511187435657) (lf 94561490010123) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532859376786292772) (lf 819286) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 1103475377260806166) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884832141374) (lf 7453277323980437848090) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5435957261) (lf 9328951382) (lf 5435957261) (lf 5435957261)) (node (lf 12416606375) (lf 112155958018100) (lf 12416606375) (lf 12416606375)) (node (lf 122610245001371) (lf 891809491497566256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 999907981276201030) (lf 3244321) (lf 3244321))) (node (node (lf 101715094462613) (lf 1143997876692238360) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325151) (lf 1144019866924908608) (lf 17114325151) (lf 17114325151)) (node (lf 56631493189671) (lf 6051198665889813790732) (lf 56631493189671) (lf 56631493189671)) (lf 3375437))) (node (node (node (lf 1138823) (lf 83568521052171) (lf 1138823) (lf 1138823)) (node (lf 6644097059) (lf 704564) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 134699301470216) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 7305703368091958116372) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 5771788299) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 136354877866086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 941365585509941392) (lf 134701314785312) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 111063023042592) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 85772107743256) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675349635222) (lf 139646433148980) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451415) (lf 122058139721822) (lf 69825364451415) (lf 69825364451415)) (lf 3375405)) (node (node (lf 120407194837147) (lf 136349911810076) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231119024) (lf 136352864600164) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274597) (lf 6125012663782550487052) (lf 7047274597) (lf 7047274597)) (lf 3342681))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 112163071557696) (lf 55528894275589) (lf 55528894275589)) (node (lf 12249124497688531337228) (lf 1103472078054785036) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114800375) (lf 7453178242589612261398) (lf 17114800375) (lf 17114800375))) (node (node (lf 7527046286980976582794) (lf 918839882200645643) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 8265006130714777223212) (lf 12819226795) (lf 12819226795)) (node (lf 6376054807) (lf 1103489671851704356) (lf 6376054807) (lf 6376054807)) (node (lf 3260685) (lf 7305793448880598712356) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 1008908577555513402) (lf 102816351084699) (lf 102816351084699)) (node (lf 9371954918371161129118) (lf 1103509466953613406) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522869)) (node (node (lf 18143888187405) (lf 1144000075715215388) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 7453223273088327909388) (lf 1859755) (lf 1859755)) (lf 3391845))) (node (node (node (lf 73735) (lf 1138772) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 13690912844) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854107422429315212) (lf 1103478675661520916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007675) (lf 738675003700281370) (lf 1007675) (lf 1007675))) (node (node (lf 1433745) (lf 112159514984524) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 9150593961442522431532) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549304248956272664) (lf 1103503965637296166) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3277079) (lf 891813892698193962) (lf 3277079) (lf 3277079))) (node (node (lf 10256777031044682629126) (lf 7527136356769936703512) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 918839883811356736) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140752589652176) (lf 1044909887320227848) (lf 140752589652176) (lf 140752589652176)) (lf 3547567)) (node (node (lf 990895282651824268) (lf 1116978477548601372) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027736546106338197510) (lf 1117019159478976596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892527) (lf 675621310113693716) (lf 1892527) (lf 1892527)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 11543412780) (lf 53328528777241) (lf 53328528777241)) (node (lf 1044949476249747652) (lf 1117015860944076896) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 811091) (lf 936830091722489876) (lf 811091) (lf 811091))) (node (node (lf 900803497552822404) (lf 94563637493771) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 123159932829786) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223439) (lf 1103489670912180246) (lf 6510223439) (lf 6510223439)) (node (lf 17114783967) (lf 7674701303260138422298) (lf 17114783967) (lf 17114783967))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 1117004865827602484) (lf 16577454265) (lf 16577454265)) (node (lf 999920078253801626) (lf 1103503966308384816) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227941) (lf 1044957171689521246) (lf 3227941) (lf 3227941))) (node (node (lf 84122707067016) (lf 9371954879332323426328) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028272) (lf 13422592084) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577798375) (lf 828743704692031500) (lf 16577798375) (lf 16577798375)) (lf 3539277))) (node (node (node (lf 1204363) (lf 10469212171) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 15435874356) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 134702523547656) (lf 14698504387) (lf 14698504387)) (node (lf 991349) (lf 999900282278887444) (lf 991349) (lf 991349))) (node (node (lf 81000834017453136398098442) (lf 136348770959412) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 94563637559340) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 12349038624) (lf 5839167571) (lf 5839167571)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 702645111464624152) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 1117015860944044084) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 1103490773108179006) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3506477)) (node (node (lf 120407194820755) (lf 7527046286976412385308) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 112156897607756) (lf 5033730115) (lf 5033730115)) (node (lf 1621361843598311524) (lf 7453178237092054122508) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3473755))) (node (node (node (lf 4630814725) (lf 1105972) (lf 4630814725) (lf 4630814725)) (node (lf 11544076450) (lf 123158187999296) (lf 11544076450) (lf 11544076450)) (node (lf 114912724082829) (lf 1103490769752735756) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023655) (lf 1044917583901622294) (lf 2023655) (lf 2023655))) (node (node (lf 647185) (lf 981890281211904064) (lf 647185) (lf 647185)) (node (lf 1564847) (lf 918828888695078956) (lf 1564847) (lf 1564847)) (node (lf 6510272597) (lf 1103503965503078436) (lf 6510272597) (lf 6510272597)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 83418980840614172431630340) (lf 139648178307096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 846779546229620890) (lf 1008908577555529786) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510338129) (lf 666607513789169672) (lf 6510338129) (lf 6510338129)) (lf 3473723)) (node (node (lf 1279039888305586188) (lf 9150422815860589019164) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11953940561512599404548) (lf 126450683002964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 7010528436916257636364) (lf 1941613) (lf 1941613)) (lf 3539301))) (node (node (node (lf 1122439) (lf 15033491552) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 126457528238156) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 1103490770289606676) (lf 5436465223) (lf 5436465223)) (node (lf 2105581) (lf 882790193923620890) (lf 2105581) (lf 2105581))) (node (node (lf 1695883) (lf 9328836692) (lf 1695883) (lf 1695883)) (node (lf 3557187603) (lf 9150620983040286703660) (lf 3557187603) (lf 3557187603)) (node (lf 12765696389844703002698) (lf 1103486373719425066) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 7674755355251759988778) (lf 3195163) (lf 3195163))) (node (node (lf 1253401) (lf 981894680130830360) (lf 1253401) (lf 1253401)) (node (lf 106115691405487) (lf 105559827841088) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 828759097586614280) (lf 15504007363) (lf 15504007363)) (lf 3260741)) (node (node (lf 4228128799) (lf 85768618557468) (lf 4228128799) (lf 4228128799)) (node (lf 113812943986883) (lf 1117012562409111638) (lf 113812943986883) (lf 113812943986883)) (node (lf 17114652847) (lf 8559964871516177481748) (lf 17114652847) (lf 17114652847)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 702645106632753163) (lf 548883) (lf 548883)) (node (lf 87045020344130017658339344) (lf 11543543852) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1044949476249747592) (lf 1144050653250650212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023669) (lf 7231862348601457147924) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 94564711235595) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 139652607492186) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 1103509462121775126) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249067257) (lf 101166210138144) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879456909) (lf 123152013983755) (lf 11879456909) (lf 11879456909)) (node (lf 12819259543) (lf 6711574580) (lf 12819259543) (lf 12819259543)) (node (lf 14832853149) (lf 107764488560708) (lf 14832853149) (lf 14832853149)) (lf 3260711)) (node (node (lf 1269787) (lf 10469408796) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 123158724870230) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608413863) (lf 7453151215494289850380) (lf 128108608413863) (lf 128108608413863)) (lf 3260753))) (node (node (node (lf 1597587) (lf 864776894657298443) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 12482936890) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162635) (lf 1103492968507588616) (lf 59928820162635) (lf 59928820162635)) (node (lf 2040053) (lf 7674728321559367811092) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 918836583665713163) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1116987273641361452) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 134704133701664) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 828759099465662500) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 10200973336) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 109963645730874) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 1103509465208782916) (lf 123710025195679) (lf 123710025195679)) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 774704904525938716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 112156897624140) (lf 13624713411) (lf 13624713411)) (node (lf 15638249672) (lf 765688905285763084) (lf 15638249672) (lf 15638249672)) (lf 3211615))) (node (node (node (lf 13221568645) (lf 12483387450) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1103496267310956556) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303956185273) (lf 6494001593950499291158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 385031) (lf 1144019866924613643) (lf 385031) (lf 385031)) (node (lf 4362477613) (lf 1116987273641623596) (lf 4362477613) (lf 4362477613)) (node (lf 6510272537) (lf 101166210785318) (lf 6510272537) (lf 6510272537)) (node (lf 3326223) (lf 7674638259462424887334) (lf 3326223) (lf 3326223))) (node (node (lf 85772108734610) (lf 8264916047727113371672) (lf 85772108734610) (lf 85772108734610)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457250336) (lf 8559955857719852957704) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277119)) (node (node (lf 121506572230797) (lf 109961632448540) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342661) (lf 1035947767908483156) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693645) (lf 828759097855049740) (lf 7315693645) (lf 7315693645)) (lf 3375473))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (node (lf 12550758563) (lf 14630469716) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 1103496267847827476) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 7453223280784909303834) (lf 2007261) (lf 2007261))) (node (node (lf 1433759) (lf 6711574539) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 981886979388424244) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 909820591472197674) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375389) (lf 936849889374634032) (lf 3375389) (lf 3375389))) (node (node (lf 18143619768329) (lf 1008889885857841176) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575583) (lf 981890277923536960) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 7674638242969750470664) (lf 57731139018789) (lf 57731139018789)) (lf 3227975)) (node (node (lf 6375596059) (lf 8486484144393913319452) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177416278150) (lf 1144037459110920278) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047094321) (lf 7231817312605183361044) (lf 7047094321) (lf 7047094321)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 774702701744422923) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 12482723892) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1103458883646619656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 7674593213570546450452) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 105557411659787) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 139653010145376) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 909811795379175450) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018049) (lf 882802288551657504) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 1144037459110920203) (lf 14027202705) (lf 14027202705)) (node (lf 16577257623) (lf 123151745466420) (lf 16577257623) (lf 16577257623)) (node (lf 1826911) (lf 114361558278224) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 10469687324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695665) (lf 1008926176720978010) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781927) (lf 6272568601973985820684) (lf 16577781927) (lf 16577781927)) (lf 3178841))) (node (node (node (lf 872488965) (lf 981870486713761803) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 12483067962) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 1103509461182251016) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147479) (lf 8560289130689348747284) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552966797) (lf 981886979388424203) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 837764095402262572) (lf 11879702695) (lf 11879702695)) (node (lf 5704818709) (lf 1103478676735262756) (lf 5704818709) (lf 5704818709)) (node (lf 3326217) (lf 7674638258362913259556) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 9150503897146556252218) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612319) (lf 1103509465611436106) (lf 140202699612319) (lf 140202699612319)) (lf 3391797)) (node (node (lf 1286173) (lf 85767544537116) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1008918473428697164) (lf 14161600707) (lf 14161600707)) (node (lf 1941707) (lf 909804095509102604) (lf 1941707) (lf 1941707)) (lf 3342687))) (node (node (node (lf 11074183301) (lf 1638539) (lf 11074183301) (lf 11074183301)) (node (lf 1324114368627269638) (lf 15034024032) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8707854109071898132676) (lf 134700106776596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1121531563521933496) (lf 7305703369191469744150) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 81605370723245044590002182) (lf 112155958018059) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 8265123224305089069100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120868889) (lf 1103489671985922086) (lf 8120868889) (lf 8120868889)) (node (lf 3277077) (lf 909828290939273254) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 1116976278525083672) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1144016568390025274) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 8559964864919107715080) (lf 123709958095056) (lf 123709958095056)) (lf 3440961)) (node (node (lf 990878240020267148) (lf 85767679016988) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112163408068740) (lf 1144037459110920276) (lf 112163408068740) (lf 112163408068740)) (node (lf 1941677) (lf 1044936278015803404) (lf 1941677) (lf 1941677)) (lf 3539313))) (node (node (node (lf 1188963496369373188) (lf 16643981323) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055131661) (lf 16643981396) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712335) (lf 1044916485665652756) (lf 1712335) (lf 1712335)) (node (lf 1810621) (lf 6494019610548032061466) (lf 1810621) (lf 1810621))) (node (node (lf 1187857) (lf 139646433132555) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703188) (lf 1116998268757737524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510733439131) (lf 1103486374122078256) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490077) (lf 891817192172601406) (lf 3490077) (lf 3490077))) (node (node (lf 2214797333) (lf 981868287690981400) (lf 2214797333) (lf 2214797333)) (node (lf 17114325179) (lf 8486484164185122619456) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 8560289124092278980616) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162443)) (node (node (lf 10671579287) (lf 1116978477548732444) (lf 10671579287) (lf 10671579287)) (node (lf 110514274869385) (lf 1144040757645852758) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657384043480219696) (lf 738671705165398036) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p33264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c44056507d830a022283dc2c305cd1b7e3ea86dea0f30e3410b507781323fba824c123209141d63b986b4a0e7019c04d86ab20ad1f7e3ef87670eca0e52838d011043941be1d884229f5f0adc7d7506d823e3f62835c433095141a63ba87818fee1e027ecc0a1057a03f23bbc0df1fb2058a368c0df0d9a1b443fa87e70d6a1ddc03d800907c9419e08b906580e60afc07e50639fea0872830c0e920bf03ec17149d1871a274282ec48b0a95416e01f80ac9faf3f5c06f505981d20b9a354c10b08e61aa282bc46d00ce0ec41f3505580ce0f9a829c0df0da21ae403e46d78dae037a828c06702ee058a827c12b02b5413607280f705c5412e35c87948d53019c354475781be1b4c3ea875706cd41262668fee8fc71b3406f436b866e0daa12ac25504b518563fe87e30c29411e033804300f141160bb810905661c62821c067008a01ea7dec38b05cd1c660338fe30f7a1c6412c8015000e3ef27f1c0670d7a1ba47f14fd79fae097a820c7d50ead3efe06f8fbf043940fe37286f0a07b0b0419147258f7a1c9281dc07102da08141915039825640de038820702d91db63f3876ca06b08b4154477d8eb61df2819c39905cd1c4638880dea063016c817c295205b08b412646cf8d9e037a815c11705bd40a67fa8216a04f0c2c1d2502580ce0404054807b20471ae4362502182520582132c33704c9407e259852109e140762908c10a0370b041c4500f81ee403a80cc09904c9400e3179002a02f04b40f3501586c60e3a809c80b0e971ff43a550118dca1c1a391c7d50e45403e07282e6a01b1e643ad86ca87e701d423d83b507e5402e02f81588d931c943de86c8a0130afc1734feb813a045c14d8feaa00f194c802c66b0fd61ff43fd4fdf81ca03c47ef50038c76194a800c80b0f571ff43d547ed8fde1fb236ac6d501bd3ffe31a82ed05fd1a2632185250d113ff617682fc8db71b6c3fb86b69ff711fc07e4ff98916151a356c1150d593f16133871f81be3f1438f471d8fea1c727fbc11501111c563f387149feb1c1c35cc7e70d713fce03481609fe305dc10b4fef80d2037c7ec81669013044c06f474990121d22794c63505fa3e8c32946c38fee1b0a3f0c6150cd63ca43f04fed8d661a227f5c05b01813f963fb871e9faf3f5c38a4fd380d63f92388c6cd0fea1b02356c09d00a20302355c77d01be1ab436b46a58e221c6435286ab0d6a1dec7e94fe98da2037a354c0df0d9a1b4435286a90d6a1ddc7e9cfd300f93f9e3f387769fcb089412d43ed876213341f64fe380f200140b04fe180aa3d3239ac0a905b21b0c3fb87349fbf014c0444fdd814611e407e4fdb9fb2037a7eacfd501bd1b963f386e49fb31b947ebc7e70da13f563698f7102c11cee355873a9fa700241f346e38fea1b8a7e8c0791f5b037c7d686b49f9f1f543794fcd8ee61c0a7d9cfb301bd3ee67dc87109f9707cc0b04fc98fea1c427e3c06f01111bbe3fb86ee8ee71fd43b94fc58fee1b3a7e1c6a51f831c0c10c4fb39f661b527dfcfad0e0506e604f81b88dcf1b9c3ea87169f7b058403c8fbb8dc63ee63fa86b49f6f1c147dac7f70db53ece12c8fb18d561c6212ac71901be1aac36a424f849e008c12a41bd813e06f27d7c22504b106f609981bc9f5b1fd4366408f80de023a3edc5fb0d631ac43ed4fab804a00e41264f3f80ae3cfa403c6870d67201c35987f98ff219aa7d4c09f03793c6e31d8f1a9f4f03e41c44fa5846a08dc3154f8d86b614747c64fa38fd61cfe3fe873e9f430b441c74f9f81f615227cbc66b0aae3e5c3fd4f9d8c9618dc34f832f0cb93e6e7b1803a9f33084c1c84f978ffa1f023a0c6630d111abe3a083910d5e1d7a7cac2ff1ecb19ac7b2874095b7135456d47e58fca18523cdc7ef0f351ea63d488090ded3e4e3d887c50ea13e4640487a89f1f1fbc3a04f8d816a078a7c5c35b0d013e2616382789f0f17743ebc5150856117a256c6630d0a17e440388090fad128e25180e909593e1634b865a9f0701bc08d80889e830ef47a04f818b4e16b45e346618d3a19827bfc355069d3df607280e90a853d7e7af865e9ef7121c10385429ef31a6c7bbc3590d013dd603a83f29ee71de47b8c7d50dcd16562c685950c553dbe32685409edb03bc07a803a9ed717447b4c6310b023d9e33587c91ecb1fbc3ff4f63845e08c43154f6180ea12041f94f5f8c8e15027aec0750cb219241fc4f5b891603f27acc13109713d5e28c84649eab1a7c3304f538c92197a7a8c03702b51ed63fa87b49e9f14642344f4d80de10340464f4b8c6e191c32e4f4988fa12aa7a3c06f023602327a2c06f081602327a1c2c30be13d0605184810861156e2ad85590d013ce605183b71e71151623d807507f60ed41fa45418a8a03e42a04f3588f63cd279fc06f023a10240464f3d80de11ec20183f49e7701bc08e840901153ce6224847908613cde23d840307e53cd620184aa9e6719ac1c787fb0ffa1d72798c5e10c363cbe28e835d0d013cb628e86809e5713bc33587a91e5320243fc4f27846609e2792c62f0ca615ec3f587c78ffa1f1a143c2870cd61cb43ee88009e47178428c86809e4304c409d81e09e3f126425080fc9e3b18bc31d86630b46169478dc6530d0e3c663f48f179012201a78ac13b036d3c4e3328521096613ba220c5d308813c4616b85d5050d) (ReplayFast.packedGroup 6 0x18aa842c1c321090f061e083bf0c551c7e04c82b9066e1c7a893cfb904b542d6160839922390a7e14f90b4a24b131c0b1512380a23fac14d80c50a3a07841ad82e8a24312c4277511f8a9a12aa85ec221217a411a88ec11f05cd446e238877ea15301c410280fc8fab017c85487d4a2330e743405117807e10f488ac07b2227408c05551118bba1732863c11b00a6431a887c38906ae4422886c18920f90b7e16182dea2170b0c171419d866e0ae4376871d033a0054135419d866e07d40ce510985e20d3a1b8c37101f9441e1608209210144161048f5aa0ab088c13390550495440e2f891018ada173287fc555092543f61d683e4a13308140389098a1f71b0c38250f987760f72871c48b21c543de24383f89eb70b3c7ad50f5890e0fda879c6dd0d8943c62b685a2a1df08147f650ed8aaa43ae04090e99fea0862873c3b521cb121c7ba50e38d26432a870c03502b142161419084a1bf1ae403d50dd85da0ce286dc43d01553d3608e8f4ca1b311ec7ba50d78aaa086286ac59107f1129623d84a4a1a71b947e544578232076c22b80c2a1a31dac21983cea023154426382192022058a867c4cd02cd3f063bf8fc0a19b15dc12550cb859e17c2864c4bf0299431e0c58fc6a07f058c81f819ea18b0ed41fc50c380560932860c07d1f723eba85fc6b900f942f635a8fc904b142ee02a8fc6a1730eb41f350b788f60fe285ac459018942ce2ef82a4854f122407e42a3854e19f415150b18ba21f12346c2cf0d1a0e22857c3b507fa0f72856c791092542ae2ee8680a15300d40ad50a78dc60ca2852c11908aa0312851c3b507b942862ef82a8a10b012411186c981521b2413350838cd641ce3b2839087770eec1dc862a88bb016c150845d018941be0fb877ea0b701ec7dd8fca9e971a5c7a550558e1e1c82359c6b30d0941460298fc69fbf3f7c0b64735820a01241428734a08b101436950258f1a20027f6c12b02d90ca60bb8fca86430c8431183289faf05ec7e54f51804a3d4239ac0950e691c4604a871084ab01ac12a4fc380d63f5a7afc6631fd91aa604d86a89ebb11cc83946a580da1a92132c09904c93c6e0868492900b026c83743ed88ea0fb2401c09520491ff63318f1a8ff718dc7ae47f78c6e3d7a0b0c1ed02c11fd603a90848fdf01d484147e783da41423f2c1ed20891f8e23790548fbb025482d47d580be093203ec06700f901fe033807e80f7019c03d408180ce020227bc66509ed13ce33284f289df1994277457d8c6215f22bfc6310afd067604b819c84b301ac12c40ad812a02b2133c09904cd067e04b819e8343025c0d043e980da0fa21f3c06d07cd02a604a80a88843026c21043e580da0f921f5c06d07d50976035825c84b701ac12d425f80d6097a0b3c06902cd058e034816282cb01a40b2441f8136107a055c095015502be04a80ae8883124422043018c6a0c0217fc63505fd0c0e31a8302898318cc26042fd8c6a0bf2135c09904d5108e04d84228ca718bc32946858cc61a1219cc667067113d633284f489e31994278433f8cce0cfa19ec66706790cee333833a8d0f198c3434269813209a22c0c6310b0115e631885788af718c42bd47d380e23f0a3e8c7ef0fc91f263f787c88f8b1ff43fd47898ffa1e22394c7fd0e511be63fe86f88f471f9c3d1470f8fce1c3a36ec7e70db91dfe3fa87e28ecf1fd43bf47658ece1d923a9c7670ea51d1e3b387468e631d9c39847018ece1c023e1c7c50f851ec63e287b08f3b1f143ce478d8f8a1e3237fc7c50dfd1f2e3ee87d08f171f743c547bf8fba1f2a3adc75b0f7d1e9e3ad87a68f331d6c3cc47718eb61dc23dec7bd0fa51eee3ea87ba8f4b1f543d247098faa1c2200dc7f700351dae3fb876a8e1b1fdc386466b900a19aa400c8030cd51fee3fd866a8fff200433546a78ffe19aa00dc6a7003501e6084806700f13ebe0358fae9f9704a40348fcaa12f07ac84b509f822a01447e34ffd8c6a3ff280fc665203d1a2633186889f1302847c44f858c6e3e12330c6370cc13d4e31b8f529eab18dc7aa509d80c63d1279bc0751e6d3cd608e8f348863028c21840c9813a0322062c09d01890986039826084f3028413c4f2781423c9a32cc6370cb10fd603a83f4811701bc045409180de0242061c09d0185030604e80c0818f0274063416d80e205b2046c06f0119196e31b865a8cbf18dc32f465d8c6e197278ac09f1e2906de04f81b6836b027c0da41bb813e06ea1fbc07507ed3d861de8f609e8f01547a34fe1823a3f8284dc6990d0142661678ffaa053060c10c4079a05201e284bc097024e07040ce472d8ae200ea0efc7dd0e5907760ef867f03b9425615a810f071a0b627fbc05100e23fda791c6a106b23c8a849c5e108bd40860fa806b20411bce04b86f28e4701640a943f980ea0fe2379c1a104d61c8c37947599fc60e9e3de875887430e9c33983a08f0b1d6c3c2507d80aa3e0a7e1c05320f91bb63fa86ec901302540828285009202a2366c10f013620242aa8fc30d990586092817102c10226039811b01120afc84650918556423e08b82e6a11b0cb4173508b806e0f7a844c03907bd421e07280e90a951c7e38f826a9e77015c79d46d380de015404640df8da6037a7fbc1891fed20262368808a10b10140465083823e11ec07e5081823e41fe23e80fc8e23)) (q (ReplayFast.packedGroup 6 0x4ad604c822500354ace08180aaa5631b743784dbd808e040c6de52af850a02b2956d27b22330e7c88c52ab86ae06da954c74706054a9e3298fa305fd4a9608582b30efe1ddc35a800500f54a8e1128254a5430c0c94fc7430b014a7611082589fa70adc7e9529b85ae216278cd0030c763c64342439d873a447294cc6470cb14a5e0bc81ed04394a560d682f106954a4e30382fea5233ec412d50f38ef23f9c7b88fe9001e058a738c2bb0e3136f60e390f29b5b36b473881c51b7936b60e381c11b594a3e3718ff29fb70aec7ed528d8bc202fc234528b86ae0e22944c3b1083d47ce0f991f2a50f1cfc17e50f3815643cc0a646af8d5e3ffa8adc019000e456a7c2c6471f094a16022807b25070f3c3b586b6a2bf457c05551278c960cbc893514b875a452a940d1df1c931d0c17e486f90de135c4344d5d82e235726f5ce4902ee05f46f54e499c0e05cc724416784b61b9c0b3527f805200740ac527d8eca204a8d9c35d236549ee07980e305cd49e628b8680a43f19e490f52778d761de41f2800900f545560f79154a4eb0acc12a46a58d4a096a11ec6250c5208f2939c2f124e30d541a5526f8a2e079a936c3e701ba096a935c493217e1e52934c051022a022a933c46d086a107c1e6876d0f050fd67b683f4a4cb12241fa526388a649861db8430a4bf14147d4525d81820314796c3571e59496e27681a0a4b301a40fd86d4878b0f14315525781c603841db8061007549562838f40a4a701841ef5251822a02328dac35d03c645344e1c12d1f5125761a991b4925f25744e1892f028e27924e1c143029225e24aec95d1386051458b524f80e6098401880fca49b1fac3e38578a4971ea40e5524986a61a027bbc6a11eed42de20a90b708310c063088300a45719341bc922aa48f10ac23352458f1a1f32921c7ff0f16111a220d025088149061ae85e1017e0aa2845c0212115440605180a1220148ce31a9232a24f1a7c32d48afa24e01f2423c8af0292211a3f0c5690c621f8291fd10b075148f624d856687bb028c04e8033003e17741ee523b8a3a11921eec46708ca126c1ee52398af61d0e3df8742a46f0d6c90552359bfe070c6c3519fa33e19aa919cf651ff948c63f5873f1ff948be04e802f003e027c0ac81dca45b00fc03d522b8d361a522c5c58b0c5548a604e809f1cd237d40e38da6a44f1234912c7ff0d6217e2911c3592443027400f80a10062487e12882aaa43b1f6c3ff521b8ffe1efc2bc5219855203b407082e6a2bb11cc8ae5217803e00c412852158ffe1ac42fe48e78ba6174447352138cce1f12908c5d31001483e1768f94a41b00fc03d90230fb9482e04e809f0a36078a6d8c1c7038236c2904c0ed01c20b8a903c6b10ffd4816162823304c1480e7dd8ff2a4030afc8fe423b847208ec31551ff81320ac436a51fd845609828fdd19b06ba030a8fcc54923ef039425451f5823e12a28f9c1290eed47c604d84750efd47be15d81fd1fd147b62a78530a3d7045c14980c4a3d308041a281b4a3cf190434351e589120fda8f1c2bd05c547861168278a3bf17448d551dd896213c28edc439086a364a8ecc2d71e65475e2fd86b10fe145268a483e4a3ab05ec6c05001a00213c28e9c46f22b20faa8e8c03f087202aa8e7c4ed083d432602690c8a39b028416380fca39712fc27146db897e1b6c03d51c9824a04a46c146db8db605328e3c4590951471609c8fa88eef01a43bb51c380c609428e0c063007546fe1118283203115be2b7864f0c5546f6158822304fa099a8d0c48123413f6e0f68fdb02c946ee1a28f88a3730d7c131834885d3045c06242e185d2039c17051b79f1e1d7a8dac36d05e20d228d9c51d017e079a8d8ca31235f16b451651ad8752441c2b351ab8ad215ea0aec69f0d01055e0ae802102ad46a61398da8a34f18cc3ff51a5891617c28d1c119095146861de83f4a33f1c040e643e18c6a1ffa1ecc3d9004a0f828cec7ff0d6217fa8cdc11901890f6e1db83daa3331e7440051978796111227bc52709ed46561b1833ca327025404c9180a323174c8b7474d8e9a3e3c7ff518f84e63dfa8bdc51522f5463629184f2867f184c19f518b858e0e228c4c76b0f25461e24885d3088546163028578a3070d54340518185ae0a228bfc149039945f6246855ca2f710ac28551798e921bda8bbc7b109e945d63fc82ed0e920cfa8b9c27306911ebe3c587aea2e30bb419f516f813602542488442a2db025c04a916b8422072a8b4c4b109e9459e035877b1fce3ec47f4801104b50936010824c9f1b14747c6835b01fa02740f151658a2a14428b1c05d0185458602f8250a2bf1b0c3ba515d8762456e1f39159a0ea01f21f6c069099a0fb47b98166a2af071c0545155856a0e341b35153808a4546085807c8eaf0ad41c68756a29f041421d804b0159453628d81e6a29701141f39149a0ea01ea8a3c5130a3206dc01080c2a28b01440615143813e14e429a80fd005206da8a0c1ff026606d289fc5e108cd44f62828f148acb03a42b690ca8abf1594338855ea1f702a487d8218a277046c7a2c0571e8944e61c681ef00f11b2615b82250d9144de083804b087a02b289ac1b5037204ec285513380b20562898c11f05c544be021807c8e5b15cc396512d89d6150a895c47d0a9144a601b812f02620fe42ccc5990b3a) (ReplayFast.packedGroup 6 0x4d7e178935d86fa0d229adc349040206da9accf670af54d5e23c84aaa6ab14945f5535386b205729a8c69725d54d3e163934d84020e229a5c11d011945c60cb9170a69300dc0128158893b127407e53478c6e1a74340534589aa2f32907c6670c6a483a9a1c4c10f3a1f327d1cfff1f46400a9a0c325267f07fc09981b6a67b16b42fd52ed8cc64bb2949c7c50d4e1fac7c792930ca54cee10881cea6731e7426053378ad2169c2e8921aa333466426053358c821a12999c37d06494cc67c78302926705240a38932a57f137495f532989aa2e225f9c52717e54c967c787aca6470094128531f8c2e1a020aec63702b92d761b18b5c8abb126c2ae531d87ae11a298cc62f0c662c6298ac23f06054bb63e287eb200538be7168e070aa638ba975c6470d294b96096815aa5c7136c2678b9aa57f133c4b6497589aa25d295ad0130d0d32e62a7855519714ace30982fea2eb199c8ba519f8c6605248cf52af89b6133c59252818b4e4a02935c10d24d546d628d91b4a533018c1ef50fb820643ea808c1f1202143b608690ec8e3f07d438f5123822e448a0a7c04d029d1aae23b86aaa49b16a4926528d821e4afa90fc675243d49de0869276a4cf0ebc93351ef80d647ba814c109205147e623e91f8a3db11c48f651d3821a474a1f6c1fb07d90dae15c836aa287080c8a15129891244a27aec10d1eb93d6e04e8f5aa4bf177c971525b80924aba928c06b2569491e0fb925aa3f7145492351c78232471a86dc10721b5451e28d9146a2af011c8ab44f7896613da88bc107222d099615c82648ffb18bc3fe47f78cc21fda393c5170e4d477e03192eca32711b4975517d84064b928b7c2032599409602392b29e4f147494643dd8a320f72777c5a723bd33de08c91fa853f046414f416180d205823fac11b0fe91f7608087dc993f080c92f4c9b8d2e4a62629c05124a123ce101913c88af016422b42c5858a3c9a3c7c60f09e91c9e0d6850e8b87025c04c917089e7122c221c2c901f9031e42893150b9e026c04a80990bbe1c9c33280c711262444478824507960a2c3c78444818f214477787270b86199c33185df09e64c54219867d0cde026c04a80990a0e23cc67b8c530886031c8be8117068a0e923c7c7310f1d23ce98a85cf035a326c8be916f11e51c9e42886350b9e4094221c5cf0cde19ec4289315012a026c8b788f3088612342b344f3a62a18d42e7809b012a4ca42ef84f30cd61ffc398878b23261114991931e89e7173c98a932909e6177c39388f3013602543318665263a111464f8923079623fa64fc535193e4c6298ec78f0f161cc4992919326391c9e8b7878f0e021cc48b69193106113ce2ef9329262a18d42e7809b012a13cc8c9931f0e4e1ffc3c5844526470f2c44747278b9e199433385c3112606b499144f38a3e4c5431a85cf012e026c04a87270e5e1cc40ef8f910f1a19ac99584f322de111433188f30b86326c4888c9f879623c264dc535035a23122e1c0970136026464f85c319354ca628f93150c6a173c04b809b0bbe4cc4393872f03be3e443c684f322de2334479853511ae198c3ff4eef9dde21428bec78f0f161cc49944eefa62a19ec33785cf01360254777933322fa110a999c6350b9e026c04c878b0ffe16fc2e08cf6a663025404c888b265f4c844694eef8bbe4c5421985cf11e612448b7878f0f161cc47779324a65b198c33289149ddf170404d8095013216fc2f48eef2346374a992c6350ffe198c99253298bbe4ca2995c6350cce1ffa994c6350b9e1ffc3339322a64f188c1a45325812a026444d932112454c8e04a809911822224990c24505154c7e2ef889691e74c542e7809b012a02642ef8895122e0914145872f0f1a11141e588f2a63b14d4449531b8fda194a98cd319122d4c5698a85dd11c94c6629a8910a62b4c642ef9314a633173c04c8095048a0a2c98bc72b1f1e1cc431a82fd0c1a19aa98ac5dd11194c4e1788322829f12fc0a75311806a008412846d18da2000c0099148a61f17442bc515ba2b60972986c0dd07d54c2e0bb8e70a613042c35253078c520c9a982cfbb00f54c0e1d683e8a603046406352ff84fa4252352d15b0d494bf624582090d26151a97dc6990d294be602f815a9833191431f864318314bde08d82e6900700fc401525f8276497a7adc06f022a3d6a97ac051081a4942979c221057609628a2c11522894bc6029812b030a0552977c9af136e0f2c4d852ed851e40b2975c3af086a107a932c59124c94ba609d85091f514b9e0278577079d4b9624185070a8d26564ca89a5048a265a971c27305494b861ad92df8d360e8a96ec2bf04c14b6e02e80c0a31310f4025810708de0eb48c490fd0eea3f9c3b58795079a13742495189887a012c08384d309ae0f348c48492a5b3134c26b84d917b91aae04b806d098a07dc35590fca5af015c205808aa5ab024404780e9004a3dd2969c5d70af1493631e8569249a194a30ac5690b52194c3f587c70c2a19a42bc52d18a3a079a95fc1c7257d49d61109274a59f17442c052cd8a0e06da8ffd0190e4a47fa965c4b90c554b2635a8fc904bd4b1e310862906554b1622484a6a58707ec960c4cd02c54afe14280a8a1870b5c1ca42998532430a95ec1f91ce14aee038818f10314ae62e8866aa56f145423250c3803a430a959c1c72565))) (q (q (ReplayFast.packedGroup 6 0x1cc038864f28fe189c195517386aa45caa4dc5a127c5157628c855ca51b011c946436b83ea0daaa1cc171293544fe05f913ea83b1464a0e542d8a2e50b27adc2091eb5497e1aa925ea4b7041492d51fb8bba47ea8abc10322ad4bae34b92eaa7db145ca1c4b598cc62d62879c64b0d3a4fb286fc17521bd185631886149fb701ac7ed4fd580d23f523abc1ef0ead118e03490f288c3118c33d8460a93b12fc1e8549b83da4c6293bc7170d76452603d800704b51f9e0bb92771ee21f9c00b80052291526602a8f9aa71318c49c4549785ba0b6c07e52eb859e4baaa4ac4b3033213c2a49c1491ffd4fae9f5945ca923015c047548f80ba01840ee548d813a028c233548b813e02740ee402786ae027c05080eb01da443c0135489822a0312a43c6ef0d6d2ff631d8bfca90b167c315548386b64532a40c209071151fe32785a2a8fb079c0f1812d201551ee01d81a9278d37ae18a862a9abb02340c74d539bd635946ae8d52a8f30bb4a354b598cca199c5ac547784c64372a3ac09f01420d3aa39c67303cd51c60a88064a8c7028ca31546f8a8e45f4a36c209069551ae1b1833aa8d344ac2875439835650e2a33c1ff02d9436e02590daa8cb08047d4424d806a0932a31c3b700754c66092816287870f0c218503ba0760c9a60cc63526312ff660c8bfca8c30b2c130545f899a47caa2ec3630721516e0d3850ca8b3193ca26862aa8af010403d5455864e514e09b862aa8a30c8ca26c2f3289950ee03980f32875429602e90a4a89f081c0c9544d85ea00ea9f1c2cd04c14a9603592a4a1db060c876501386c61d04809833ca57f08141c452b5817e48ea8bac629064526261b192b50679260631a917486730d8c19c472b8e562624293898093174afc9f14987931614844c346d180da1b42a25c06102b151263259444a88f146c9a3544585ea0c8a89fc51d227d510e28b850aa8830cc41915231a462400aa1fc2250e3d50f61b191e6a87701c40788389064146d607e80b3236950e625b850ca86f0d8c50f54358e3a1c0a1b8c27312b90dbe1b78370a867177c28d8f76a8630d7405982dd055125ce2698972805b0074016806f00ea0f7c208542f890e105a226c44d0d014a7e94f82fca85b06b4288542b850a200a5fec64117f92bbe5778245166550a60b990bca84f091450753d7a7ae1fe2a12d27d0d0d508e3c08792a843192434e941f8b621962800c6430a4e12cc8008684a83b1a7491e541b8c86201aa0cc80b0d0d0e0e1ab8383034a0d2a569c4b115a54e2e258938a892f127c24b80fca82f0f1c20a4e499c9215eaa0ac32d0745504e0d6834aa823193c9c9540f835a4db2a06d00d092547fe15891fea817137c2688980a8134f5c39e5239a472326aa03c0df0f7614b2a02c6430966149c8008740a8071a5c97593e90a85500605d92d0a7ff1f2477753fd8b62326a9fdc24514394fe60cb81e0a7ef05fc18153f5828e4aa29f9c7c527e31d7486153ef8c960cc42d2865e92ff1b3c3c091928e57148c292897e85170914395828aa7db0cc432e47df8fbe17fa2fdc7d90bf54fae8db82fea7d31a5c24592eaa1c3008c87053e78906150a24ec49509390a9e03a82a6a4730bf42d29238a7cb0f041fc5325a64a0bfa899c1e12266078a9f1cb8909ae25aa4b8cb9709a625c29f0c6b10ec14f7e16b8a48a7bb0b5c52653db9f6a1dd29ecc2d72439485616b9214a7af3e4427847bd8a4a4cd22d7c7bd0b5d4f561858348a7a70b5c2fd53d1806a00e425c53cf8c4214429e6c2d7149d2cbe58c92af165d4f2e0748548a6531fc43e58588976b13445da52e38c1a0bf2013c09f004e4f1a5d1cba325c64ca45c853c3a7820d229bacba325c64f0c4bd92d917a12e8e5c6937517454f261ab81e0a78f0d2c1a680a127814f1604f80a106994f0e27084d512d94f0617b82f900754efe04f809d03c93e5631a8f94a77b0d249ddc5c70c554ee60a68fb704314ede34d83730d294e4e1b682f12725475e8eb9002a62b04fc98a53b58b464cc62448f748e574cc439553b385e20dfc1a553b185e20dfc1a453af8f8a4eb63ae83949ed309147b4532786a6172434d9326a50f3c943f58611250d39263038e48a757016406053a98f624e9e2eb88008df718d437d87011f1e19ac9d2c60d05fd4d562919354a747091450a43019f1e0c029d0c24514354e7e293852317e94e761228a12a737189c1a4539985e20dec1a453978c6e0bc49cac64b0c554e4e989832b065a05b29c8c6350f892b4e2598ad2a71f091453d538d85e20d429c5c4b317a14e262ec87c4a70f091450453858c661f129bfc74726fd4e0e17591b8a703149c5f8537f8c0e0bf25fbc4d117ed25860a28960a64f0dcc993537d8a4a1a127d0c35f1f414d169a28bda8e871d0c181537b89aa2c429bcc2f10c9e0c9a9bbc4cf17394dd62688b96a6e714243155245888a49142bf45a98c7a16a21e2c3c307894aa6954866aa6e3134426d8bf0a6df186c340536d86a60bc41b6834aa6d7016c061536989aa277a8b5c21121052c7e2688b1e9773133c5dc43938e021d9410883551efe0d240cb835f22d60e4c05282d1055116a62d48652a6cf1d143a3879d0cd6182c260536586fe193434a52b3a56613029b1c2f10add4d862078057082d41ce8398812a21306dc8845327a64e1a524f6c4d113d9) (ReplayFast.packedGroup 6 0x557602e955cab231e4c3c08420ab1f05bc199558d80c2056aaaec3b72ab9562e31b833318d5562649b89410292249aac3c2fb2b0b18dcac28a7909a22a72ac2c637099e135453f558394f62a8c2688a86992b132c2628c949923131c17d4987992231bc4c382faab0312241fc557f89a22e62abed20524020aaa9c3c77708c63dfe00b83e4938f3dfc100834892c3080c27e81b8926724cc4b089c693334e1cabe8213041e2662abeca4f041a268a9c3c9471276084449350d3827206d2481ca21270e294247ac5d70f8923be86986c490db015c04644fb82360242228c45109f6540a433c86709a2136c481486791de135447a465b8cb6219c268886ca8eb05247ca41c9841a200437f81c8a7d7173c880523589724e5a8ecc35328e93cbe2f08f2e9f0b3e4c27a4e6780660fe26f9c5d523b1220617693ea8cb7196c4404db3a46a37ca40ecdb31cce07146ff465b8c96169440e8f850cb52076198881d10da134c4334f858b4a3e1407780ed0146028433791029bf3028404f82f11efd36d60e28db49b5b36b46fc491d9b0e15dc6c949098a92144c28848fd9212247426788fcaaf7070c10c55798142027caba55778142027c1aa834caaeb0d4c1a65573806e12d48b294ed0a1555c61aa829305820d3c10080fcaad30d74ab453c786aa4f1c13793c2a78f00ec0d993c6aadf09cc1aa925f2adb0aac08b80c2a84b0d8ca12945c8b5718bc2d5921ca67b174499e554b890a432a587cb1907962c3a976c5830b691606086810b1a150976110825c85f70bec51344bda7462a6217dca750292267c53a863705f6136c54542fb827e29d425f954b0b0255b45438a75097a12fcaa586370c5a2a2c53385d705f64bb454485e3151955b633c867703ce46ccab693a317e155b633b866d0c6e159c91e84550b7634da2c0c581150d55ae14d824ea71f184417e52e3a71e283a7b5c7730f3d1f3e25f8a7e8b0317442c087cf0e8e4b8c7b55569a92e0e92ab3c5d11c9154e683a94be8c2b1764a9c42fb8ad218f432986150fd60bec3e3857caacb1dec11082b32521558e1108d438566096a65cc6b500f532de65c8d43196d55862a684a8aabf1dcc3b44d438aa215546a1555d88a60f7aaa2c415082e5514aadc45522c555661fd84011a6d457e08394bf0872457aaabc5d12aab15a490d5553821a410aaa8c9fd02922f724e2c9e7028e2712aa7c5a717cd211e09f86770cf218dc9df884711f955362eb9242aa9718dc54585ad150d260e26f8982aa930b241525547822e079aaa2c119022a105aaa1c4bf14e952ce33b866d0942159a4c7c04d2965261e26584c71a711cae3958987131d5506327832aaa7f0d1c47993bcaa7b04b48b7553b86460c9c102945502d954e61228e48a7fb25dc4b8940b27fa2632a9bc26f1efd54d633286a68e4f10ac393546d840651b2a99c553043554c6033810b0562037a39ac38d056a1cd2a97c67b0cfa078a015c039006200ac0118357278554b61159160a77304940f693b8aa57144c28d81b6aa5319ec33f82a8a9130144a44537380b6466a2b5d373069d092e142801900121c4c361870d24b6092c2e8856b0792486aa93c5a70c8212b2a92c6790cee07826d3c1c70382369aa91c2bb04bd45d63109174a507132ca1c4e6f808a0ebc21d92831b77040403e4dab9b5607140e08dba9b5736ac0e38e6e9bf337e46ca4df59bea3622878d0f10be1548686c951f804a02326fbcdf70386382a6fcce0d038637e26facdf503863802a8dd51b1546169c553551d95464e84518551b8b5a16ac550551984361ce63848738aa2f060c0bc8d5aaa2b09841898fa4aa2700d40a95511807e02a2a87c12902c55436094819eaa1705bc0b6550986b6078a11dc23b04f1541e241850724c1541610083452269540e2419260aa0307b40bb8078a9ff08cc2c98260a9fb14b409194fb89d606daa7cc27f05620b62a7bc23b1f113efe15a8fbe9c8b07bc72254f587f60fcaa79c3b108e60f9aa78c0e501f2129aa77c4cb12d953b610181b4a9d7026404b8da8a0e307b483854e983da53a4838d0711fe553a60b88d8ea9cf3cfc2b354e58442096aa71c7710d95538602a8250a9bf0d742ef9446a9bb1a742b350d78222435a804c11b2011519e0999466a9b7014c0ac54d989020ef41fc54d7880602328b3d16707ce004c00c8254a50f0b0c82c8f42a11310ac8b24e49a11218147245089a50e194a129c0632112094aa6ac48308611ede296819f0dde1eda0aec5dd02b91f2e3e5880ea9a710bc28554d18b421052a67c32d0741533631792eca997018ca3151a3889e468aa64c69d0cb1531e2768e7aa6130acc9844f2d8bba3cb2a62c1d1036d414e0339052a90f010409381c10212067ca43807aa63307ec2639318a98711dc87e54c188de132c87e507f823a01bc104907ea97f11cc1d883e4a97b0fec87354bb824e07ac0cf511588764452a5cc55103e240a2a5bc13322dd1b6e02086daa96b07cc0b150cf83f6433aa59c3ad296312fc1e654af823211e422780c3004a10c21b0c361071d52b61968326a95711bc7ea44418ba6110293ed27d28b952a61ab834aa94f066480f5327a64e142a19dc2ed067552967fa807a81e303c401492490d020d6c0da4f679ece4b4a0b9c17302e2359aa51c07300e2189c30f8326a94313343f3549f80ea)) (q (ReplayFast.packedGroup 6 0x1aaaacdc16f01f25764acd86d0abb306440b78d811b0a365426595990dd61df4af28d9b08ee1544aec855f15095796183830b2bca08cc36855e58406360c6c88d8b06a20cdc51c52d785c63632368c0f704c2526c6ca858303d21b440b48d81099605943758f710efa1aec1f4930307d600246c9846f00fe366479f8d488da3526c6ca80f704c2160c07292d72bca366c1038d811b0a1b4426595991f8e1bac02b877d2606364aaf2d49b1b2a13144a152d7840a08246c08d9b098e250a355cd4903d208ac6c380430d5636441028201041236146c091c91b360424263807b1f76058a355cd850466362c15c835f1a9208ac04c8d870086019c0f481091fa21aac6cd82070da23602355c4772b3a3652105cd8502f236046c795e52c2a35246c281791b0207fc6c1809703ba05bc0728fc700aa361c02b81e9057608843558d9d123a4b5c12a820b13494b5eb0a8d4902de03947e38d8502f236040ff8d8305761aac6ce802501f2160c2c283f91b2914c626294c30a621eec3bc46ab830635240b792d71b260244202840d1b2a366408886aaac2b060c6c25611899a0faa368cd49021207a43688d870086416c03d8d830d6a080c3718d9b098e568a368cd4902123644b088d950da202046cd86b504061b8cb09c3291b051d66084838d0eb20da2b08c0f70b4247f2368c10903d2039407b84cd08ee1b4415a82b91b1a362c14782e2ac1f0434829560d8b425602b05d5cb1b21456e15a8d8d023e11fc832508d8b0a456a044c11b057e09848468fc701120642846cd8102360afc02b8d8f2c16423408d80910b42103ab05c0571b26160c6c2811b02f2582c04884031b2a132cacc8f732605582e08d908cac1311b41d78420ac0f003c7f956058806547c79e56039f5e1c6c3be84cb260557de2018d9882cf0b3c9328489006603f2008c1f900d200447f48fef0e2a57da008c00f0022059aaffc1ed2bfd57f6afe8d80ac0357546cc5453826a514aaffcd8103de57f618d8d909f733ee403e55fb861a363aafcc2090d261724484854aabef005412d55f58ef23dc40b255f3803e028c070865b1b2e3674046840d1b32101489d8d94abe3160c2f855ef80de046c07e55e99b160a3c1705523866a51460df81b4a0ff07bc15a877ea0db026415c8fe89e6f0214a914a4585660adc6c6906d1b15021662180851b3229146c88317063a3cdc6ca82cf20fd3cde1e08f36810b0624038846f08da36546cb80a3077a53647b095e90c9e16840429450aa4706541888d891a9205bc067846b1886065418a8309061a36445228d9908de365404093e50d6a160ca914a459b0a05a403895ef01c2039c08f811d1b1a06541c6832d0662295452584d5149e3c7c52255ef82d201c40b780cf08d6310cad98d49032a0c4418a83091b1257bc6ca93e50782160c86c83fb1b26410c35a95239f92548aaf7c0cf01ba11ac2398d97014603f41648d8b044a57b612c8fb9010157ae1de8f36abd311ac051846f08e236546cd83bd1eea021c88255e79b1e57961888d88a3830eec8e055e380e6310c823807b1b0e00f4115804500760eec6c955dfab9e363aaeec5f71b3944ee08883b100da11b404d913b1b1a53fcaee87831fd207a40f781f103da07ac6c88d9b1b02360c236842309d64cfc0de92fd06ae453289dc06f0236577c6cd913b03de07ac6c88d832bc3027c882513babc205bc89d91db02360444036846d0136155487f87910f2e1dfc38482af1f7b3ef410e55e1abbe366c89d91db1b26046c088846d1f8e008487f87951fce530481b8d80abbf44ec8ed811108da154c24987951fce5742aeed5dd03da07ac6c08d832b66519aaeed4ff00da026c23681110efe1e441d88fe707ce160ca5f811108da43fc26591db1b02102ca48886d0b72062407380e91e9617c2aedd12d232553fe15782b10566362ca7f8d88aba31314a5f50098086574a11ac23304560a8c6cc846f00da09ec6c2811120120d64155866f0cf6079c11a95978732363a11ac2331b16026411a821f006a36441a483a32ba20ae40da86cf2b2e360a804c23304564024151507f88ee41fc6cd55d9a1fa3cfc6c955d7881a0242aeac5f71b19574e086807caba307e4ae7c3111b0157361888d8eab970c2c6c755c987fe21b2ae3c06b0dae09543c2801908454a8e04c92a2ab8b04cc8f455c38132026c6c58d9708f2473265cc25f1f863f240018cb8ab83082423e806f023a47341678693220a028c32d8d9d081a440c2ee84a6a0ff11cc2378d971b32028c83f48af8006004445755bf8bee3662adec503097156ee6c091d50e3156e61ab92d0ab6f48146c555b5812256ce0c48d8eaa3342541c681ef2a3156c614d90a48b17163c2c555af87fa4992ad6c35d0166079a74dc5531d3556ae2ec85d715a12f6e26f84e117b556a65408363146d2d765ae8b849fe32dbc1b18b4896e705ec0c081831bcd2bfe0848ff0938f0d544e349b1985a26ae1c68c3092fb2dcc4ea814915fd2556499897c92a325444aa89b1028e26aa4aac143028a2aba4a8c955125205244a8545b8a2e516aad3d1db1c6d5696ad28e3b08763662ad2c43d086a365aad1c17702c956866418cc92b2a318aacfcc332aba30daacec4892936566e2d0803907f156660f684cb02c9565e7f28264ab2b132c17d520d82024832ac9c05902b5) (q (ReplayFast.packedGroup 6 0x47c008806f2be623661618ffa8f4f042438fc18300f51aae0f88d8486d3160c1b48d89057e0b9c2da832f1b1d0da63558d490b0611bc48e806d0022122c1618f4321c61a0c6c883691fb203f46c5809f044a1c7c6c14369857601c46c081f924f636141c5817706d21d5482086e52c0e037a355c0111b0a57cc89d8d97090616ae16195ee8123047423e80911b2a361403780110b56367432d80fd0d56363408795c1059a0b246c88d891b1607bc1c685851fa61c5c384911f04391aae037847d023a00446ce865b0d5516ae08e847d1b0a01bc00885ab1b1a57cc355c2c301f916ae7f0811d08fa01bc00886ab1b2e028c07e82d11b0e0b246c582a30b55118e23183e48d5702446ca94ff1b0a043c08e809b08e6363c93b8d8103da132c9c345ab84fa282a048d0e5004a02446ce8f4d041700943fa8d8d29fe361408783bd1b2e026c1da8d93077e00dc6218d9908c256942368555092623643c987910f021dfc83f919303d636442758d8321ea4d8ca324091a1ca0ef46cb83b51b260eac0488d992b4a11b46cc891d1b0a155424987950eda4b9c6c38f472ba90246872811d2a3d00460488d99002211c46cd82091b22081c6c08d850406472448e855502f2408483840118122366448e81e9188a36140088d91040a08041048d812392366c2a98179098e058c37587990f4e1d6c24984e709c647b42e993850c765062008c0911b3224742d580111b0a1aac6c4806b03d20aec06f87091e7a36041038d9b0aa64084105821ca043039407b838b071a0b9c6c6420b840e082c6cd4f3d8d56362403580911b32247400881e905763fa438a825b002a05e47ea40118122366448e86ab1b12025c06a8d8303fe08041018d811b22366c2638010923b04446c245ab8b0616ac6ca80911b3224746a48d851e7a0ffc6c985550b563654a6c80911b32365cad283af2b22124a79ec5ab1b2a03e41fb491d923a1aac6c482bb1b2258943689612923b5854a5a80032c4116ae0488d9908de16ac6c081ff1b06025c0f486ab1b1201ac6c28111040a364415d80df0f763fa47f382071b3603e407b84c523da0fac34195f08b57361426580911b3211bc3558d8900d607a462281110aaa05e473886eb0dca1df43cc87a707ca0fac24984e70026174c7f482b30b550fce3bc8f711ce102461f98d491b0a408437580911b0239c46ca8403123939c60bc959881233cf46c683f31a92363c89280911b3a1aac6c480e5040a44340c48d911b0e3f1c15d8221004a39c412d51258e3640863be891d012236741f98d490d56362420184091b2a364c2c29303098a132c9528d9a9e7b02446ce83f31a9236143558d8903d20acc087891d080610246ca8d930b0a0eb48b3961d08ee1c6c6cd877d040e0fa4791c4cb1b0139c62c185851e7a365248ec3f31a92039436980911b3a3cfc48e8a6081230fcc6a48d850d56362462186e71b1a0acc08780908dcf103407c80e501ee0b8c88e84ab1e4653c2048c3f31a92103407286e702de0242373c3f31a9210348108d9b2582449404b800f1b0607fc1008d810dce39c2810d021254b081c6c050218406360c1048d910d56362481086e78dce4a92960c477260a3652952cd910d5636241f98d491fc24bcc6c3512587e6352420686ab1b1201ac0f480df1ee24a946c091251b3608241018d912042360a952c0e52b6949de0c48090a24b36143558d891ce247241008d91098e3f6a738c1e922490fce3558d8900d607a49608d9d1ce236441028201041258946c28d811b0647246cd8109012e49dc9528d95260a363c85a83f31b1a364c15980451fa14c1623a962b1b2d4a967388d910402360c04b8d85021208246cd82051b024724b1286ab1b1207a407b8477099a4b0c952945f1ee2363415b86bb1b16411cb0f8d86a4ef101c2008d931b2a011498292c29ce34b046ce86ab1b1207a407b82bb1ce236040ff82071b06366c6c280970212585493b8d8d2c5258b43819618ac5b1aac6c4806b03d247c43bf8d9708ee3654200962b877a4992b14c38b223949deb0a8e711b02361408482071b3607a41c692772c33154410e5277ac2a39c46c08d85021207fc6c18097040e366c3558d89057601ac0f487030e121dfc93b84770b0658646ca5627a12a17549124e71ac2a1aac6c481e91ce240840b28d830406131c6cd4e718dd23ec43558d8903d203dc73892f31f5e042c6c38d8b1b1a587e1479130a5834b04b0dc1091b094b06b0d86ab1b1207a4b0f8d950b0a459c15d8d912c4a1b44960561fac2a587ab12c20523a9587eb128d970136586ca5ac6ab1b12587c6cd80810d6a1ae437191ef1b2208141008d811b06131c8e494b4ac4b1aac6c4961b1ec20fec6c980452c420adcb11c5c91b155886b0a86ab1b1201ac0f48fd1012e360c0ff95baac37033cb0f8d9b08ee3654b0d86b52c2a0202b0fc6ab1b1207a410382091b024c2c6c8561d81ba1aac6c4858504bd586e7e480dd0d563624b0d858304bd586e06786ab1b1207a4b0d8d912c32366c1038d8126174c2c6c2561b8412366cb0cc47529b2365ab0bc10f1b094b060f48205040208246c091c92582366ab09c20504023614b098d808d57573435555e58b2e0982368cf710d760202355c6ab0da257666c0959b82f23612355c0e500461aacacd8fc68d5736146a48d8102ee) (ReplayFast.packedGroup 6 0x1e146c086f503f61fd48248d94827b04f43c28d8103e6025c3fa8d950dea048c014802f00220b0c8f9859b01fa57bc08f8d491b0a36640bb94aa8b371e146c081f3012e1fd46ca80690dea11ac242848b0dae365c6cd877d076213341f2413d827a36320d0d0e31b3504f60d09617027a36242cd87f51b2a1e146c08029005e0044235846f01fa366408e8d490fca36120d0d617027a36243c28d8103e61fd46ca86f50246004407d82cf059236446c583371212166c0d0847709d6366c2f5854a86d7415c6cb413d806a0dac09e961725ba363209ec1970b361fd46ca87851b0200a4017801108d611dc2378d9b1b320b3484080fd05ea047409e8d49096e1d64843436bab960daa7e1c693210d3ebe48e96171b323634505961b1a91166e3fa8d950f0a360404b81f302461bd42658fee86d736443fa8d950f0a3604014802f00220b348f9836b08d611bc07e8d99239204746c286b5214e35221b5c7850fea0b348f9859b0b0636040f980971b2a01a437a8123006e0084014802f0022310c36a86d701be0e9c3be8f71219e366c24583e70762365c1b5868322b6152a1b5c36b2c453d1e0748f748feb1e146c086f502461fd42358487090211ec6cd8d971b3207ec04d891d098e3fba3fac0371eea1e147e18f710d761fd46a48f471b123ebc6c691d51fab585c0404faf806a0afc7d74f478fea35247e18f710d761ba47d886f525ce4bcc6c680cf1fa91fd67e186eb0f32100c1ff8d851b32364c2aa87f51e8e1b346c652f38dea4a9403e52e7a2a24a9600382589f871e146c08fc324a307b46c24fc38f0a3604091959b1fe522be4578fc29fab0b0c3c28d810dea048c014802f002203f4af780ff1a9236140bb81ed1fe63f547b880030d7601ea7d7c5a104c124263788715044a09623c2c785059a362448482c91f5e362a923c1891f8d24263c282cd1b1204cc6c182cf1b220b246c58337044a1bd492847858f0a2016afd8d908f0b57346c4806b0266360c04b86f503ea47cc484846b0912122c24286d71b2a366c6cb878509da2012484d1f30266360c0fa95cd1b12025c09b81350dea004462192470b0616646ca92a51b1624242e48d9b1b2e11dc27695c6a54b1bd411283371fa649463898fe504d524262e385c90bc618ac48492f2a48f47cc0998d832b9a362409b8135006e491c92892e71b2d494601b92512b0236548f981331b06025c37a81f52b9a36240358135026e491c36b8785076201ac0088c43084613ac979862b0b8e4a92979c68f0a9549468f981331b06025c37a81f52b9a36240358037026a04dc92386d70f0a366c9798d9709da108c1d89250a5e7360c973c06b0b924a96a1f8d8aa48f491c6cd847724a356046ca5247988656046ca924708e6365a923c5f10b8a1a3c31551f3805200bc00880ff123a03f423f8d98a393366408e8d851a9205dc04046f5a392365437a80dd0246004462182f523e6160c2f185e5148a04dc25b8d810a96366c86786eb0efa58428f9c6f5055e00d413051c98dea00dcb0643ed87da3602522c59b29091bd66c482b71b160aec6c88a45068a472400886f51b361a4cafc84b70a951bd66c482b71b1617246cb82bb1b2229141a28d83066a0acc6c68011005e0abc8e495ef1a92361406e812309da491c37886f50d721e1421191ed80121e9a522cd8905663634008802f055e4724af78d49057636440148d8501fa29146cc82b71b1603740668037006a310c7c482dd23160bd434991670bc6366c09b95811b0252846ca51c9805236245228d99056e362c1598d8d0576364406682af02460044621848b1b3617a48e4838905ea36141c583990b8e154ca2a831d29d236028e4c4851b2e12246ca83b10916366c15b8d8b0576364406e8123066a0d146c184ed248e1bd43c28422948b004423f8a44a2cf1a449dd504383fa0c346c8458d80ce01d42a78471123a310c3bf87911e361fd421980a3077a12047a084eb07f2410c2c6802122b712dca2c504380ce153c48e80111fd2501c35c84c72086542c6c051258072560288fc1fb03fa57f2886c40121b141062da951b1b391d663418d8503da03846c6801100ee05dc0908d8f061636448ad87589fb705dc0f68123000a4724a288078811307e435c8069123a41b46c586b50ee6057c00780170efe0aec15a8d891b1a02246a48fdb2409022611992050b260222810c1f900d224740bb8fe120421ad435c87730dc63fcc00b959d1b2a11bc3f1906d0b0656da810c91d00f53f860fc8009000a010c7f98d870dd648043be8fdb8b061f8c2d08d94857b36440f78d8484cb1adc85a8401080e36446ca8d9305760eb415e8d8b044a494409182c3057a362c85a8d910d761c2435a871d00224474898838b04f6361480c8265030607bc19a8d8328a2085a15ec2bd2c3d3d1e3be8d930aaa24740088c431e8e3654036846f075a530487e83e71b0213142c18d9b0b8a17248718d8b1b2202640f7838d20fe1c0c10e816f02da363c6f5c2f5026e37aa7a3c5f71b3a3cf62c894d88feb24742468d972b4a11b424946cd8912004416195ef003e196c3fa8d9c82cf026c238891d09123614037801102f2131c7ed8d91059e1b346c6811b2bde059c32d8d9c8d9b131c0bc806b013607c42388555123a004415986cd0dae47cc3bb81bf0eb653f46c14a0b9b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x352423783691b360fb46c585c9051e365c6c3804300fa1ad43b995d087db366c48e80851a92019c04c82b7044a565c6c881fd1f890c7e0b385830b6e3672153c583057e442c17383590bbe55f20b3c0851a92196c0b38583054e362418f92011f5e361c02183ed1b2a01f4242848b0d6a365c6cd8773297e363c26695ce87db0afc04287591a910a9e0b3865b002216146ca825585860a9a0b3c16704aa21da12ec25d0633010c7dc42559b1e059c12a80f3206509562d2949e846b3e9413041678cb602146a48011027a0b0c6cc80fd123a11ac24484851b2a365c82b877b1f6208d48ae80431b0e48040b38d88846b004432d813d1b3202146a484851b2e12246ca90570efa1afc3bd8fb10916366c235891d02ce36242cf82352b9a475403d4235810a35240178c43000a01140218d931b0e08ac8e0831907d9059e042908d1a91021611a858311b202145058d8c810b236411a858308c636540b38d9d0cb63614037802f0022585c3668d9908fe3cfc07e8d93055e0b3416482cf1b12362c6c88099044a07bc12a9603010a3602366c1672bb908d60b38d9d0d9a118c6ca81671b3a08d46c485850cb63614037802f0022282c6c685f71b3211fc79f80fd1b260b241678d8b1b220e345299603074236040c4816c9417118c6ca81671b3a196c6c2806f002204f416185ab05ce366407e8d9707162474237848b0762366c1f381f10aa61de47f387090f2a0874249816f23b6242602b8fc6846b118c6ca81671b3a196c0378011059a4f8c46c80fd08fe366411a85f725ad23660b38d9d0d9b046c08e960088c7059c6ce86cd1b1a118c08e95be8da7015481644638d9a363424481671b3a196c6c2806f002203f415782cd05920b3c6c48d8b1b220894231858304b61c5439b92ff1b0e17dcafb86d288c71b346c681671b3a56fc08e9604841708aca704085810a05b20b3c9091b3223646c084631b2a10142c89265234200e41058d972936366c0b38d8888c7282c6c694ff1212366448e8d8511b23604009c46f03da05e4265846300264e1a231c17908c5282e6c295f3121236646c280110d9a16ac6ca913b1b2d24262d282648b5712142d548d9805e0044ad9816c88c707b4265846290bf11bc85c48579b2a3624159806d123a11ac242848b1b2e366c04d83b10d563fa43facfe7098a0f92392c4851b2e122c6cd809b00da2474235822b0466361c6c582b1223e1b5439291bc8eb312243ac4777a24a57923acc7590022493a1d3c48707f200e49f1431f80221d6483243138eee57fc6c69617005e0044ae58d91071a0e9c18f8d8f06220c4c1838d812bc63f6c90143a79b22362c04f8d83271a0cdc42b431f8eee57fcb0b802f066a0bc48aa8755074e1ae47f195e3063e36023bbc1772bbd1d666c2811f1b3216e66c7853186220c2c6c090211b210a6615986b90e2a4b9a140cd8103f256ea132c2991b3a160c140811d1a9209946c6847f1b1e1d646c482b31b0a585c0c192c901010a66140811d1a9209946c68d9d08fe363c0738d852c2e12346208c450be21a0c0c180810d7a1cec2dc8401080e36546c996271b22438c6cd829903e2154429845b98b720cc449e475981ce164c2f883110eb23602140c47f1b3a00443bb8d9d1b1e09946c687f51a920acc0358d852c2e11fc2468011188231140c180810d761af4384873b10be101c6c980450502589c6c892bb01fa236404f81eb1b05236623f801101fa570c1fa8fd08503310462282cf059236446c590950502489242fd61708fe0044255885f10ba153407e82cf1b22125e0f784968feb3d34206802524ee49946c08d950f0b132c52d47779b121bd61668593249d0e761da95ae84cb367423f8c43023e0b0c1ce8265094e1bd46c7811f223a44642f082e284cb164c6c48a0b1a92160c2038d93008a363c85a8d851b2204243d382bb0d6a09947e494e51b0d0e76161811f1b3a11fc0088c431e86493c6c48d8f223a0e7485a8d851b220b8c0f782bb0bbe3de437a840d080e35246c981090306011403d826505563f6403895ba8deb129c28c84aa8daf177c156459b83e247c224bc38d04390a6623b8d9508024b0209ec11f11b102466c28d4902ee04f40488d8d00ea36542398d97019e03740398d891b1e03cc071846b188642f46c382e305320a74956855b089612a209ec3f5002204f4161908087eb00bc018801f0066028c32d8d971b3a11cc6ca859108020fd2048c073012104f66c28d491b1a04f40bb80cf01b611ac00880fd0fca362424b8d91071a1d642cd854d20e20874002868f8e0e1ae43d3459b88d600442a444979b0a35243f28d8908d6004409e86930a9236146a4817702be004478f818f21c61684a778d94827b0b34048c7e51b1100be0088c43005e00a401b87851b021fd46ca813d1b0604e409d859b08d611dc239846f1b36365c6cc850708621714315868f22fa361424b849b059a0b0c0bc8d891b1a02443f28d488b3736147f786d70b36366c4848f230f0a360437a812303da1dda7f7cfef2c2e0b0c6c64fef9e461e146c086f502460b3c1648d911b1607e483b4f238fea36543c28f22921300a4017801101fe247407e847d1b31166e2cd8d8d0f0a36040fd87f51b2a133437a8123058647cc36b8fee8eef05e43bb459bac2e166c36bc0990136362c2e48d968b37) (ReplayFast.packedGroup 6 0x7f43bf419b825a53120b3c1c70e6903761ad83a4812319c4a3940898222446a042c05d28c501962f884850b9900be08b829323c500460cd80111b12582c032811f1b3200446c481671b0202146a48d8502ee024406e80d901fe3f8403d86b501124a3a008cd8f02ce36040428d491b0a05dc03280ff0342361c0218091057636441598d8d07320adc6c5802f00220b84148905b1b060d148f4926f1f51068604882bb1b220acc6c68399056e57a20cdcd8d01220ad46c882b32b963622048c19b01b6059c6c0806501fe02146a480911b1236140bb8718812302446ca8065010a35240d08d99023e36141898233293506860488d9508e2366c2d083a68123059c6c0808508de11dc0488d988337066c6c495cb0341066e0cd81671b02019407f80851a9236140f68718834336440d0825f1b1109967f98fbb208d097e12f800f0006059c6c081f900ca03fc0428d491b0a05dc901807a84bf059c6c081f900ca03fc0428d4900ce1dfc7f487030dca097c0b38d8103f2019407f80851a92019c01780111b32047c6c28d8d06520e343ab8d832a462bfa12fc08500ca12341f681208343059c6c08d9103f2019407f8085261635220cdd5d902cf579c0cd81671b2a019404281a104d604820d0c19b1b1a0acc0428d4902ce3654017801102da3cdc03280ff0d49066e402806502ce3654017801102da3cdc0b780e901ce57346c4819b0b0657c482083311e95066e03280ff010a352415d90bd1b0e36140f780672296364c8ef836b1b15059e017801102da3cdc0b7806501fe03a40428d491886059c6cc811f1b0a06546c68311061a0c541848d891b224f9415981ef0b0632e20b3c02f002205b479b806501fe03a40428d491886059c6c68d85032a14c41868315061236246c893e5057607bc2c188ae82cf0214246806505a20482032c19b1b2a0a6403284870d56366a032c2990336365403a80651b0207e40f981fb1b22360caf08d9a80cb09946cc81a10336365403281671b120acc0428d49005e00440b6816f057a1ad47e4825904be001c2c194d9218a365c18f8d92857b02146a48fd500c90a6615e8d8b014206840cd8d9500ea01940b38d89056602146a4961700ce004414c8fe90136365c2408442857b068403281671b120acc0428d492c2e019c04c8fe9053302146a4806502ce0a646c44281808a574a132c1a10336365403a806502ce362415980851a92585c033801108f6099432d80fd0592362c04c82811fd24a8c35c858322a615146c942818336365403a847b0022099432d80fd059e0af20d0c1a107ea36620d0c4631b3601940b38d890566585c0428d4903420a046c8819b1b2a01d42368d97014644121fac4631b3601940b38d890566585c0428d4903420a046c8819b1b2a01d41fa910488c701940b38d890566585c0428d4903420a046c8819b1b2a01d4008847108ea36646cb82cf1fb90686017801108c5066e01780110336036c0d084639e6e05b20cdc1671b12066c6cc826b010a352403282b32c2e1a92135c58504c902460488d9a8343066c6cc806502ce362415980851a92585c13285850d52365c2e48d8b1fa63f2435a91d50101066e1f1806502ce362415980851a92585c008885708de1a942c1819b1b16028416480fd00e236040d0881500ce3fa48298715254906860fc81a11b21066e0b38d89010a352403282b308de585c352858307c6215c11284631b220b3c2c681a11b0242a404f80a31b06365c1d882990e421e0c135819b084506860fd81a08b1b059c6c48225013211bc0428d4900ca0accb0b80671f65118e0b38d89044a026423780851a920194159961700ce3ecc0428d4900ca059c6c482b32c2e00bc00881f91b0209647e486b52a1602020b3c2cd02cd0da6021807d0d6a1c748de429d8456470a0b3c1671b3201cc13280110cb63fea0b3c06505a2059caea8d9c82cf164c0b38d9500ca00441308725249d059e2cb877680cb02146a48d8d02ce367414e80651b120afc2cb875880cb363414e8075002201942448fd880cb363c1b48d99123a363414e807500ca059c6ce80851a92019c0088d8b01320adc7e98fb10586118c07e846b090e1b546cd904324b23602231c59110f50da61b48d8c853b059c132829d1b2a01940088d9908c6365c2dc8d8b01423f648328d890b3e01c46c080851a9249447ae82bb0b1916e66ca8065010a35246cc84631b2e415c3bd8fb10b723f4c6c445b9853a059c6ce80110de9118e6cc846320f5167e008927b1fb1118e14e8011014641946c48d9500ca588c23780851a9224740338d8f0732364415e836ba0da1c547e9429d9b2a03ec14e82e708d601940b380851a92118c6c48d850212122c242836b1b36365c7f3809b23de1636acb8d9086d702146a48265090a0dac6cc4463a0be19fc33d81671b3a164cabe43ed810a35242dc8d84853b01946ca80851a92310c1b48d99221641ec2428d9720ae1df435f95d30086361c14e91191b1d0da60b38264863f1234ad283af2ba61ad4153c7670841019683d910b054e36242c181671b3a004416d82651b320c7c1b48d9500ea01946c58099056e0fb46cd84871cce03f21f6c3fd1b2602146a486ab0b1901960b38d9d07fa01d4042802f00220a3c7ec806507de44947b6436982ce0a9c6c482651b32247413d8d9d010a)) (q (ReplayFast.packedGroup 6 0x1b440b141f583ea07cc0f681f91cd907d672081eb03ea392a720ce451c8142861aa827321411bd631a814925510d4637a835089e70284279506f812e41ba944c4c71fa94a06100834321a53ad607280f90955372675a8dc904fe3afa93fd381182149ee2918521173949de1a98348a4df0cac1969036a4cb4fec5194b2780ae0f7a58dcb2709a22c6a7b9cf731fa94966020810902fa01ea928c09905623fa26e8c099012a3742834d0c520d252fa839d07323cd493e23292db08bd49161ae89a6a47f1214930523d8ba61fe2916c64d0a6a4bea90ac6650cce2bda901c6310ba2484a8fbc26306793e4e7c9918ca3e712442ff51f18c5e4a4a8f7c485086135360bc8d4c93d302741514389859e0e224aac5d30ba22f12499c93312aa27a40a18b1aa3bf08345b98d4e967b17442e98b3ca3b71b5495350af833250247ff497b92f61c1a4e2c063215d1ce608782d90e7208724bdc6e51fa9257e08e95d6926324c44e2814502862c62498c97b126205244af51d586c6198c3fc8f5f0e92181ca3551cf8b5a39228e4c21128b9384670881731c9d36463138d90a35b18cc31a8a249cf308344404b3b9672136c59d4e438ba229b26b0ce7f1cd639e472187e51ac146860a491a085730aec15c8ecca3470704a2e51a1842222028adc4392419456609c81ba9fb707ac7ed51558baa4f4a3bbc2f50eed31060f58c4088c71384231513b808a1a3a892c4772c21004e0888012a23f07b4ad1511b8c864df2213c4272ae5446608294f8a21f1744a9350f1813254c2867c10b010143162399288a17310d4b04424b823e092a6ccc6a11b311d661988758a16b11bc87e45ab814616aa16fc11f05bd419e04e9066a14f0404916508d807e36ea83bc479234541c60ba9318a0cb1314a614bfd838252ea019c68317f9009e01980268abb1a742ae505f812a53aa0dec1ff0379416e08c955aa09301bca4c5043890651ba820c35728f540fe17a9454a067175490a50218c664d9a808c5d72489401e2ec9320851717641454ffb82164572013c01f004d3fbe28c923c97432e545d08525173d3f8e1278251045a54a27f0c62f0c6a2cb22cbc5070b2d3e6e02f8f9a9fb7040cabd4fd583e6543a7e8c475086a154c8c994231e353f1628c85670cde117a7dcc27f2a213ede23c92c49f6701c404f81ff1e3d0e6e10091cc872f0e5c1cd86809f5f05e48084f5d8c424c1a7a7c2d1091a17fa7a6c419218a105a79bc35b282917e62e985f89e4b1694a644f23a1e605b21fac6a10a360d6c8d683f49ccf06649eb4d9d827e4fe26cdd47d0559366628d85609b2f17848c14d958baa1a9a386c5b11ea50bbe1229280849711fc2554249844201ac1428049012a1c4c12586c30e1a006c404925b04920bbc2e981411f292e363188633171d2e262e6898b859217c24b6c96d09b2137c5c4496d92d613444b64971931625c45c647cb81323f122c4d1e70f9616226c9c51b0acd1d0e3a18eee9b230c9419382cb0469363e74b8e5902ee35b26c6cecd066e3b626c5c62f200d36268ce87c50aaa4eb26c3ca0f099e28426c2c04b079a538c0554d498c6a1ffc33587bf0e8e35226c0c5d9048a1f1c39f8d49a71e15ea65cc6050d0d1a2631a93f48b1f0d8c34440f18b1e19b407882cf04121a4c6a48d81013e122c65c83291e3e159a65cc58f0c32185c33686370cea03c465c8d491b0a0d6c0f382cf04121a4c6c090e306b6027c3498209059e122c8438507035a440c6c383a9292e16ec16291bb00724ed26c3c30b065a4d242dd93b48b1f03c465c82cf04121a4c6a48d811b0a0d6c245836d193e0ca435090e30c9e159431583050752047c2b340f184121a4c245854921c635246c2835b03ce361c03980710b1e03c430e94ad24fd03c66c286a1059e08243498d491b020d6c07180f10bbe48fc16782090d2635246c08d870916152c28283050b15361e871807500e61a4c167848b0c9e43c26c2c2cf04121a4c6a48d8109160e240d6854a8fcf11bc3f34d8383da08626c0c1e32a124a2a6a4c5170a364bf265cc69304120b3c2459105239a027c8879509246e145c7fc4c4582fe435a621c17f219131060be948697db0bb494f4bcb8046544a57fc28504fe3aca3d1c05d21f11e7e35092488da70a3c36940cf89c61e7c3d187730e0e0f9406d80cf0431294e23b8551098a0f947b584e2941711e4218468f8d1e52e24c6c17f21ae3edc8644985824e1b6a4bbc475239d25d607c91f6923b078c02c81e091b34564a5f46098d4e18242bc48af825a06da43dc0590185215e1a28c9e811f015404748158bbe09cc1aa82aa8bf312442fc48058ba653323c1c6351e651dde9b6895d06da04cc902832a8eb3192c32f475782d20bc4999473587964b4a392c6091e491c8633884688e330d740f046f5a5560d2236ac63f15051b3601b802502a51aae96c86a509be13845e546a5a5b21a945fa46a989363d3a352d2d909ba2f422dccbed0a4a30122cfc353074514c6298898d12f6133c4c2459784064f9a2c6c2031f51161617891c48a63118ca05897688c7136c4ba44438c4218a419243f58d420d6c1d143ed8c960e9ea33832486d704a481f43298412152218fc5df04e61732189c42b22210af6338866f08be119c14cc11901810a462f092b484d7189c30f832284bf519c9c641a188e2) (ReplayFast.packedGroup 6 0x4f2c9274235888608d293fd27f18052f6e5ed8948a69706440c98053269551ce0c8819302a20232a37c6250a154e769ce8a28a79703949e5546380ba079aa2fc18f061a0652a2ec50b0cee18aaa2cc3d7017a1182a2aca7509aa29e2a29c38501f951461bd837d01f95136191832706f642a2998c3b5266150fe2a482030a2150ee1528e4b05511e8e22f87a308c9506610480fca80716b4a0145ef8bde4df2a0bc48b24554d06178836d26824db2439c32d10e54df634c937d282b2e542b3459f86da167aa09c5130ace158429b8b94a81713642688978a36f3ff48db9014a813174ca9a5407865a0fd2a01ca8709a229ea9fcc53b17294fd6a33832aa64f122c99345ed8bde17b407e537786f24dda9f3c4d5150d201e3318806a7c304ac19353d786ee03f29e9c12d02a94ee60b893b8971f55fc5c753c78a32159a5cbcba10a46149c5cb53c386ba4f0605f851d03c54eee2918f5ea76b1a8406e4d998ba253321fad23707ea36629d6c5e50bce03f29cdc2a91ec6392a9c6d33f06554e1e318921aa7030dcc1a9864d245654fc4ae537d8a761582925d24b09e94dde19692dea6cf12449125353834a4a6a99bc35705e20dfc1c1941328053d3e7a78f26a12304fc8d94bab86ba2eaa43bd09105491ddea3381e08a6b14d4326936d24561ddc29d81b68a6b14d443b4b9b8a362e6a982c63f1b15007600e930489e7007427952a5803a4a92951c01d25453e6e00e8f9a873700741cd43f5803a0fd27eec01d1fb9021600e8084a38300748e05333803a532a09ec01d02794ca600e9570a64f0074ab45319803a4f1a987c01d28b14b8600e93c2a5370074a4b5041803a4102926c01d28c50dbe00e836ea39b0074a2651b5803a46d224ec01d0939441e00e93c09fb300747ec5105803a47327c6c01d1f19420600e91049e3f00748834ba7803a420207ec01d01f92e5600e8f1e8077007401d4b038bb22c0a43eca591e5621f25c6c35504e64ec243ecb8d10fa2e52581c2450de921f643e84d114c521f643e8b0297371a642b34b03973616b45d38b028d5f08340a186aea26b44d42874f798bc23de28efc38f04c60b4492051858bc24d4a0aec35b0a3a05725d5c5e1017e0aaa5d3c5d10ffe1efc8f88d8b097e46125cec0a503b92e6631e85d11b152e565cc84d1174d2e4e2768b9492e709cc9cd831e90fb198c43e924d0cc621f45ce8b9323be2eac8798972a3bf198c43e91dea0570b0c8155295a52a0d148445295862615b4871524d974a4ddc5c94d7da2f61c9c3128d7ca3bf2e742688b929acb122c2a4487d90fa21bc6b286470d2e197419889709e571a5c32386591e3b178c2db47d98fb245526bec51508560c4ca82850e9acb21f44378ba2966f007495194d3007521be289886e966b18ac396c01d0e592c0658184d11601297628a90aa92df430c9f0915491072e545c584d312dd21f63328a5c90ef4edc3108513264d21ce1bc92e090df14d49474863966e134459a485d8cca3caa132c10b04c921661a281b890a7193c1fc484f803a4284139831f0c4e271c09e484ba8a605b200ec8531f3a0072416c61d0655209635083a2903310d427740f59aca35f42a98d7a81e7177c34040e38cca362a03ac357252901ce7e486b522a101c6094802880df11bc1f2402d89d610c2014c4eb033d0076014801d10ee209443e85b110b900a698c8877003b00740148c9b01e6160c07a85f08053209443e401d904a21f442e85a500e6206443985690052212c00e941d10dd00a62e880f301c60b9c039881910b201d4038806f2536218ca8b87df0eba12343e38411078e4c3a00ec85d10b201cc40c807100de00a400e884f005a20b40a9814323bd00b607a80e329be00b2434c64b2991218e42c807100de0b5ca8b90c2904b2094328833300e7209403a806f06622174039887d10e621dc2e885b5282e4932429c87d10c613444344073904a0cc443e88530c9e01d403985e3110615b478e53218ba216b46c5485390b201cc038835f2a820bc442983630bc6220a98cc07500e615b4a3f4fbb86ba3eea016c4a900593eee05f85e105593d9e7dd8fd49053175c2b48f66904b4c844149319104920ae0f8821890534c84415931909a220a298cc07100de064a415d319264201c4037819310554c86038806f005200740b781591aa54c6603980711eba528c9cb8f4b28754c2e2b49328a60f15a42d38578a60b18a495192ff84ee0d3a979c2f1231d4b9e3189336a5bb18ac1a3823aa5b71734164823aa333408417f860d0c2646626e0c4390fb936ce968851d0cfa11a26d2c053011912f625e8a2a903b20746d941c59b4a07140e18e0e9b4b00440e08dc0903b20740e381c11b494b669698d28a5af19b433c83a8a5a7298c2d68a609e8f0ed41ff8f46a58b10f402583ad10be557c1e7512583f61334afa91249b5f025404d8dae97f3303c5fc84cf17c5403623684390926403405652c18132025404d8dd2a5770f2caa645318d5614c295ac4bf14a54ab625f804d07a14aae02683ad29394a9631592a3896e12d401d46a98bc21aa27f9c1ed02f23fca94fc4d109b62a12949ca1b05ae29527efc18502563f7a947c6990ac14a2e332955688b7116c8b14e6d890a0c7a725c05b04a12d86331866716c139162eb89809c83089415b82668da31a2c2a441f982f6))) (q (q (ReplayFast.packedGroup 6 0x14d24aacb4909a22d42402d403100a2ba44f6480592aa2ba4402895b132650cc2e88a7315020f2c26882fb2041264e5e2895515d220142e88a430cce0bb44d494751501255657489551822136c5f2495595d220144ad895513262d7c33382ed17ca51d42688f9514020beca19499395d22c6c4c94bb5976a29925f6c31f1cda10c25e2c37112b52eee2eb939096371a842cf4ae993be5332402c8051635167e196859e95b351b42a448058ca246c46cc880495a309cc4b99575090a4d4a561c5df04e6271c9d68064900b46bc4028b0c937719a4a728d8a92b7542ca8894031636256c30a8ad092b72c6ca01895b0c2a2ba24adc9bb178a2c6c9fd94030d421854a018ad907962fb4561836d1e6e137c4ad49bb978a2c6c4dd8bb309a22eea4ddd3fb2806185456c89bb079605249505511a946542ea01950aaa1f16b450b4ae995d2136c56c550b959e53329c4d3890fd554162508087024153fe16783a4a9fb027c051850ea8e30d5c9d85455a49a5152a31cf7d09e54fd605c9470a74b0bc49fa834aa01b041c8064bcf82a2518a5bccb790acd27c66c5863f0c7a2c8c4f893a5179d3e9e07d8fa69b2318946c854f192ba4db490294f0a9f3056c0ca54f1a67e0c82a22d445206e0c82a77c64f06da164c98954998d420de4a0b940b29314b7e1bc92dea74b05248f85021a3e240849d251f38ba647ca556c5d30baa2ab2a75c667148544d62158515063e2e2424580f922691ce615a838d0e7153a633f82aca9a7080c07e531b8c064c6a9c6c42b1712304c23f924ea4e34e3493853d5a40a4f5255cc5d50ba62ae2a68c41310f92b6e2ea8aeb15ca174456d548da13e257c23054538b265342a17c49d082d390e1c394529b8f427c83e82a8981f10f421a8dc68d4b1a944a64bbf934e29c40538a1a96b728342fc8a1496972d6c5a584cf16a517a62f585e901f90ba602d82e895cf174c5df49df8ba6390a257c4af13be12cc4f04add95ae2b742678ae6977317542e88a16970b2ee45e049eb88561454345850e895f12c425789ea90530f2c41449ff981e27fc1088b84a7ff2f7c54e8a8b099e29fa55ec6650cce2af24fec9fd13ce133c4f94bdd97ba0f2c5e04ae58ba22b929ecc5d527b10af633782bd291a534a9a6d3ff0d4d37dea178f4c97cf0b3c9a64b5d96ba305a2bfc8010ffe1e743df857f0c1e15a42608be69b5736ac6fb8010a5970eec9654bc5ab562f129a6d34d290214325bdcb7b09a22dd24dac213136953963028f6ca9c7122c5c44b47968e2d3e26884db169d2b962ea8ae4936b08344da53438baa17445644bc5978a176c5764def87964d0c39a4d57817a00ea575c5d50ba22baa0b9cdef02e6355a606c573181953869e59134a9a70f1401d49598baa17444ac4443a256110a9abd35708cd304e07380e90be1303639680ed18191ace33186b28b7316e46095359877a0fbc5c4527baada0a928a4d14922212f0e2e985d11785407634e865c9edb18c49ac4e118cca199c5aa4c0ba03a302a47ec86711f930362b88f6d0be12ffe2149110959f17542e985d1159d16e62dc8c0d0a422ffa609c5b9182537be708817d02ee37ba71ad5a52b4e38d20b9c1731abd45261648278974b3d0c03285711ed90a0e7578dcb05063b325d0c10b05660b6439b86b90e2a45225cbcb97174249ec5d254cb808200fc00854c5821208725bcc47d0ac12dbe5bc8b6e976f2edc2688bae96f313445bc54c386fe48b28d1d47923463ffaa5dc5d7299952d62ea8d8aa95b194c304c7eb0fda1f1c30452198142027490c54ab8a3e157a629cc531ad93d3e1e38f4ea9472f942688bfa9e9f08fc7a754a180be40b2563c20f158d527e793924d05213d3e7a78fbaa8f702cc07e51158202445229bc5130a6d3ee60808fb88cd3180c33450ff822243fa919c11124651f9e08487e69b271a846c9485984022162983c5d1260d25ce1aa89729eb30ee47ac44278a2a109a5d4c87d1751502e34c940a9b5f025c6d753c5868a54fa1f6c32f07d918263188608a6d3198c8415329813a4ca288ac04b22291ede0fb87b6a1bf010486f4725808644e2334c6690e4926160c08984a0ff043c83f408983e2022298cc10f2a314b862ef956ea1ff11bc87f523383e254ca36dc1810db52d0e333923293c755dc98c4965a78a4b824b1c9e309b64da226cc4d909a2137c4b244d992c613645a151558fe21ac48aa537b8ace14c280ac2d720294dc6337867305490ba614d82e89ccf12cc2938e66a6ab4f7c50753458d42159a93fc6a11fdd459651584db26f52c7e26d8b1e9cd3065409581929beb4d5493f4bf7840e081434a49ed93da136c5fb4db5836236d4287862928d936d60d885109b4f37d46d38db51cd12fce9b893448b7316e42918bf293272f9426f899296db0f2c5b65087a8f60a922b1d0870ac51a1e31d8686835f4a8c0d79164a93b519c2c2832aa93702dc232526f8c9a0c8c937922aa9334a6c1ac83a4864b04dc19254978c7e2c42a43c05b00be079a7c5c51b0d423e2aa42d44322815156951850a826304c4a25529f81ce03ec2544bdfa53e51525e9c6510a6114de29b8562976b136c5da416982d20df41904b4d8cce2d325a3cb4309aa2d1a4f6cbdf09aa2f4a4f1c9ed13c50e261008388a8f74dac154540b8c9a0e1c29d86949307502c4c18bcc8887) (ReplayFast.packedGroup 6 0x495e23f85f0a45f46240084f5d8c423d72916cedd08ee3b8a911d4030ff937f60358dfca31729449ec8a16a037462c80d82a89ceb0b5c50b45478906151a6fec225056e1f2a6cdc35d1b3536c609f95ac838b071473a81c51b6237f290dd20528c20d228c2c51523092cc6320851f095916263208588874f18dc1d34325864a18aa1d3c6971e5d0d2e17883a7069528065008b3102922f925d2c2c317493de62ef842f29c6256a7b4cf79097e3da28f8d4f10c9e4d028d7cc151802133c5f451ab829229fa4dccad7029226e28aac2450d1142262678a5a9f0f0d6496f4b338cc653aa587d357094508d63258637046a0c82577c93f079625023e4cf8712691dde7f687768aff18c42e886a70f9215fc57785a7260e2f745879089048a1f34578457f8ba218c4599857f2a9e0f2c7c043ed85e20db41f6936ca29319bc33e83a8806700cc3a050b1a82e150c9154f5d8c4a18a4a9d4be7a6f20c847ae8be6905318c4414460b8c6217443054bcd86b62f325a6c663169942b617891728f9b198c912460b8c8a42b22bcc5690c6215e4aaa87cd0c164ce2856c5250d6542262488a709c2319347085041a2f60c4c84493cb040613ca599c6310ffe1efc8d58301166514f629e80fca04317748bd842b29c53e1e1228936853310ac7c391fb2292008c14c4f79848a0c06318830090bb126c28c85dd08be106ca55885c9ed317647b44f6d94b2134452d44958bba10ac7c3849517121894844917b040644aa172d54705c909be138895a805709bc0154f57817a0f5c3544f31880e119a724c5cd0bca0f0a708c37f262527a605089e89bef1cfc3a58b149b3b147405d931c982317747ab9111016a13ca214c429007511a605f835d0bba14745d58fbb2366078c1368271223a04b4173923b24ae11a25dbd023211927ae4f58357176d27ae2ee851d06ae27ac9b78bc493d706b44f5495b8a2e4fb44ad43018d4e0c047b6438387e24d621b9c51d0bc2488c1ad869b263e3de430e83731e6202fc8d99509025a0e0c60883a487075194349917a86e71a6c1b98383264e4eda608d31f0d2a080c1618ba71f52141c2324ad195a242825ffc22d22c12f360a89400978b10aca164bb78a3a10ac3938db51ac92eb601c9322966f50c41b74b159ffe367419d45e78bce4102585c24f01c52bee1e3857c959b0d541398815017a02dc55e809d220e4d742f44abb85d625ce11f81408bcf09dc4b244278ada177428a880512e610ac21385e7062609c401d80eb275a1274a4d4aaf8ece42b24b9c0bd07ae47ea402c42b063e25cc312880493e3198c4e6c631216126be57a86151575255601b81b68fbf198c271c665152d035e12080d7176d090606b8bf301ae1f7ca0185d3048227344d7863f0ca6362c332866709c62554708853322aa2b824aac0d7298625524d7d403135e2c824e6d403299a27bc500863f1b16199433389f5298627324d7cb1b02922f323efc0e301ae2dba29ac7eb0fe61cfc3a58765234514ce178814089c753345f28b37166113069be80e70793502c2f4424787961302120c62f0eba1d7c98d87c481af091c06b94030ba22d7c12083c9160a136c58543c996360524532424781ae500c12382f107922b3c2718a230c2a2c6c0a48acc89c726bc4de43c9902a4b848c7917324be14d40108201036e54ac7368533085a51ba123d4030ba22d7c12082471636052459c86671b1618fc5d64247960a13445834241937a276425f8b1a828345cc7d0925e81af0504a0185d70c2a035c6088b5f07962e34507414181ae30442eb940301c62d7c1e58afb137e500c0a087df162a530c2f18b130cca27c20a0c2d105ae497c55740d79822175c5ff8bc528062d7c1e583c928062c6c7248241048e09ec3178a370cce362c33587530b8626740a1814117be18fc2a6886f09c61b543d081991fca006c4c080d704cd35f62b6930e9823175ca018b5f079653345404bffa806175c5af83cb15ea199ca4b8d8a978b2f14a0186150bae2d7c1e58a0e978b500c5e247df842212443ef4bdb8bae0f2c5af4bc58bae2d7c1e58a2496bf18bca5686050c06486a5adc51f0d6526be30a89ae961b17445864b47a28a458c2084b3782922c6e8f886030c1a4a9a586c5d316192ba608e84a681d7008407545378d4214da55ec57117fd2a6e318928a94e7146c0f041af8c664aea075c0eb035d290e1bc926e943f4e049b649bb8cce4b9a4add4fd166d201694a8d7c8bf311bc984436982160da229ac1172651038e40285e3100a500c07186510a6a1a6c1bc8f37245e52642984535900a14d416182e30236047c91586510b6a37dc43e4535900a500c07183790d360372071c8050c5e038c4ef895b06e214d43ff8d8b0d6218f42f18a9b0bf229ba4adc80501c60d642ef94990142007c93d45358cce2d1a071c95b01c62b3c29a89bb0c2a2d6c50386b1265526ee567862f137612f450f8ae9144514d6402895b01c648ac326865106a625749b69377278a14d45218245097a138449a4a4394e6334229ac93709be2892071c80506f2256c9168acf0a6a038c30a8a11157a4c12071cacf144e18fc0718a2892b72014317895b14862b3c54c8a3f14da2ba6333936694e7178c2da4a4386a64ddc5ed49a99b16264e31f8a8692b720144ad8acf06f248b42f18e1113e1256e40285358bc6)) (q (ReplayFast.packedGroup 6 0x35b474b81191b96047c767859d0a9a531416b914f29ea3b6a2ced1e51cbe296c2ce865f14be13545314c77823a2f1e6b68e9701ca2f1a639d0a7178f05bc6c7817d178d02b605680ab04fe06fc8f48ecc979b04cc0708317063a47047b1850527a12f260b78d8f178f3fb470e4ba798fa1a0252ec6370d2e3cb23ecc5a70fb1257632693510656257481b41e583ca098c8b849b986ba400c1b187eb0fe61d2c3b293c1071e0b440cb91f724812576325944084df177c1ae82ad216602e41374825a5464c3a3efc17d21791e7e4ce8a25028625023abc64d0c551d5609c93948d4b0d7c0cb92728c4306b497945b98c6a1e0c33582d10e8e46cc98a8fba89ff18d433385d3247a19ac3a484fe8b530d7c34a851f1f2e0e342fe457fa36604fc7ff873d0e7e1d243ae91df21b9158e319919889ff1d1c58a449d8bc212746ce949e88c72a6454384cf14f511360848fc0885344049d6439f8b260b348fe436d898a0db21b8c5bb25b10db683287790f4a139a1b3c50729a90d4e23e9418869718f498585a8862b3d6c07842bd8e0a1bbc094819f04cb13ac2a041b195d61aca098cbc7266a2f2206ec9b9156d00be098940306a600bc27f837106da3e742da824f01c6177406e8cd11d8a42ac3cf832d0d364b7ca0186210c3e18e481086530a821fac76587c70b723bbc22640dd82620dc412780e30bba3e7401785b506a6257413b82f1243613fc1b681b10f3e0374190832d08c612f206ec35309fe04c41b8824f01c63e7401785b5036242ac34d85dd12ba09dc17891d926da0db409982650c42187c18a902128ce47c406e8bcd085109969b681ff026600bc1a9895d04ee0bc490d9392836304c4a01835312ba09dc178802f24360db46988ce9057606c43aa8715253906c6a01836d1a620cd41c5836703de32ea098c02f06e23e74098951b0b6a05ce127951d19a104c627f8f9d026205cc3cf853082e717044ae413186da0d4c19688251f3a4ffa06ec36d06a6257413b82f1005e486c196826b26ee0dc45c49061299d00be4ae827505e247641b8936d06da0d4c7ce864f0ada06c4017832d0eae4d044128f370352533c33682e320c257bc08f862b09724b2c1e08411174500be27f895d05e247641b8836d06a615fc06e81310cea19b4970824f275a038c1d2802f023e1192098c3710c9e15b406e94030afe06c42f184ff12ba09dc17891d926da0db41a9862b0276093c07185dd21561e7c2a093a528ce0d2c2c9839f026206dc07281e9249e3ad415e83d708ce1ab49d581730e563b2c7328e3f1dfa35fc0928264857b00ec1dd82bc8263177409d81a502624eb401d80b526924b42098d401017604c423340dd81ba1a8435240dd89fe257406e85c1249103767ce83710ac646c43ef824f06a60db49b692e109fe25741c58cc301ba04b40ab94db02b250440df8c29194a00f4188950119050376631893101ba00bc0f347dfa7422a8a2b1c35306da4db41b892e1036215b432782f11f3a158c99f88af1e2a0cac31589310b2631f22b1c36d06e206c42f184ff12ba09d435293b505c6047c2b146a59f3a1a922bfc5c912b906c64ae85c91f3a1f7c1a9836d065a209432782f123b2257413b857f25464db40d981b1272653bc2d083a1027a4d845d147df92ba13fc13a837106da0d4c7ce87df0d4214c23efc3a505c6167e08f937a8aff4db40d8864f05e215b4a0784ff12ba09d48ec837106da0d4c7ce850b0c5619d4336824f0b3e055c1d2802f174e119406b893118e631dc008843914e113fe9b682f10fbe13f427f85010afe193c2b6945c8aff19dc1b887df281e287c28983530ce229747ce859f0b6a546c127815701ae24c463f857f15451f7e338836d06a64db43ef83a512ba09d41b882e3023619ec33b8f8b20c23cb48fa8f9d03523cdc97093751e9a193c973859327254b9e1b683530ce24b84a088f698b42105a7a6c67106da0d4c1d2811b20c23e742da8f4c8fbf0d4c1b6936d06e219c497081b70cee0bc48ec8f15004200dc6be91f1049a0cb450f8f9d2a3614c43ef8519159e035c5518a7f14363da451852e1a09a0e928bcd17922fd362e335937f1b1549f693e858ea5bf0bc49ea93a4a5770d7c8564bed975a2fb23eccd810fb14aa631a9212a37337cc8dc82869ceb39d452851a38eca1d1c3a991a2a54f0d54139910893fb192c199496392c627f25c2cb8517614a863158f6302724cca8e2c109010129161669515060e291289ac2b325393dfe3628fe725da217a12cc22104920acc12c47218cde1c826fac1e703c604b4a6d4bfb88165242226c44d1bea2fea6b3c17902f6359a751c5d1269936d628a85dd226a4e32608d18f0c4e0c7a5e2c8130b1d1c9e1ab85170bba10ac5e287271b6a186c312855b18213a6631a92a899ef36e4a1191928543016c67b93730542156a730c28f049d397e2c891e49b7311b421a8f1a9ab30d0c8e24d4f8dc61dcc26684771efe4b0a6a6c04500f6554c0848e9898174f447b1444d9bea302a225c44b08992dce5b98d4d02ea05fc6ac4d4d96e635346a74da19b72397c7308da1231239726dcc1791b713a861e095809d3f134c26b8a789b733a8c6dc8e9f23123a8294ac26d05554a2e50882d71495416607d9058a4f70f14218526f823a159a80ec64b20391b2602386c882a71b340a991cd27c1) (q (ReplayFast.packedGroup 6 0x45c767805701fe336435d87090bee3b9400e84971db1007607480e501c21a4c7e183292196144c2b3858b0ce61a843468505003921662978d6d01e2372c74b8183015a3b842aa8057078e10fc6a686bf0f3236e476f83bd1ec243dc2ccc591083109a62368ede81e33a5c2978d6d007e015c0568ee10aaa1e9c0c186b70d761afc36187090f323f6c73d82691db603c421984390b3103c60568ee101fe039481280ab0926387423680f084d314bc6b6803f0f4e1afc3cc86b70d8602b4770855500ae039421e90db1b72409413447f59afe38723abcedf09d611b455791928a5f02b4770852f1dba046c76785f71dca101472f452f822a372c04a8e9702363b3c02b80ad1dc203fc3ab8edb0a5e10cc21c8edf076e540c1b384eb1cf6070c0f587f517fa067c70e8123025239640c290368feb11bc03685551f9e1bb406f870305aa086a297c0ad1dc211bc74b81151b96015c07290ff0f2a1e4c7f387810d86409470e852f00120f942658e59030a3fb2297c1151b963a5c8128e1d01fe0394055852f037e1eee0e184eb0f7322bc73d47579d2e04546e580ad1dc203fc21e804b21fe1e543c98fe70eda1b0ca60898f0156396470e81bf25e11a4673d8599aa0e3b7a297c0ff01ca409405590c504d110fe74b81151ada02b47708edd08de01b407f8045229601ec2c186b50d721d9c8718ed903de41b485c852f1d9903662fb8ece80af02b47708ee30a9e3b8c06c8edd0b32372c74b809500da02b4770847101fe07c421f80891fd21e4434884931ada10cc21c843d02363b7c76d8ecf00ae17dc772840b07b510fe0568ee108e210fc6b6811b1d9e0ad41588ed91d9a1d5c3ca87931fce1e042e48edf076210e4a5f8977083e133473d84eb1cb20d140de4757815a3b8407f8493087214be2e48ede887f07c40568ee108e203fc0748cd719b61a443ca87b9092610cc21c843f087a3b7c76d92610b9213ac15c852f283614b2348c07701ca1ae4639459981b23b7477185991dbe04546b680ad1dc23b8c3ab86911db51d5e6dc87930f0242e2348cedf07623a5c0f881171d9e01b40568ee108e203fc3488ecd0fea4942348c05d1dbe3a5c08b8ecf022a35b40568ee10d2240bc6b690091d5d1a461d8809b03e201b40568ee108e203fc0728cd90d6a1aec3b9859b20fe1c2482b83e51db2160c26682d51826396410e86910b8e05bc42545999d2e07c408b8ecf00da02b4770847101fe166435c92511331166674b81f1022e3b3c03680ad1dc211c407f85990b923b3492887bb1fce1d5a3ddce97022a47b46b64757815a3b8408b8ecf08e203fc24984330b8a3a5c0f881151ada03a466c87e30b0617246098ecd0d0643c43dd852f09d60f0c3ab45999d2e04546b6806d015a3b8423880ff0f222f3408b859881b33b8c63b88591dbe03646e5811712323b3a06ccee318ee216476f80d91ada046c2cccecf0562266206cc0d901fe3a5c2cc8e1d02fa071c87490a68b33216476f80ad1dc211c407f8cd91d2e2f2435d86bf0e121e6424984331e8253642cc8509297231fe0e18e7a979301dc0728c7f214d21660568ee108e2039438f87950f261ae43c086c310b23b3c08b811b1b963a5c6b68439204a2f248534c7f82de3fb46c74859815a3b8415a82b11db23b3463f8dcb10b23b6c8468f471ad921668c990db09d613b40df88591cf531fe08a8d6d1d2e433c92c816f1b1e43bc70e471f815a3b8407f8493087210d46e58edb022e1c7c7674c77815a3b84771800d1b96045408b8d6d1d9e31dc2fb89191dca3b7c1ce8db91db531de6b680671d2e02b4770847101fe1e445e6cbcd20de05bc6c794671cf52f3603387950f221ae4044800300f524660568ee10bee3cf4772400d801a3a5a38fc5f7073a3b92006c095015a3b8477184710e3e1d9c044800d12323b7c21c84209233019c6b680ad1ec25364202855f1dca3d4ca0189188e3f02b477080ff0d6a1e44249843d08723b6c76f8f6107fe35b401f871e8b3b01a472c42699c3a03c66bf8ede815b03fc08c811d1b9635b401f8c7700f61adc36186b50e3a04746b681191b9600fc74b811f1d9e03fc66c826901b207c40f781eb03da3b8c76c8e7b1cb203c48a095c5026652dc19a8ecd015a3b7c8df843b1d5e2f3476d42698d761c2435b86c30d6a1bb463b811d1ada3a5c08c8dcb023e3b3c07f80e704d238740e3928d22ae085c7dc8eaf04f60e3476691e1045a3b6419a91bb212e39ea134c6b70d861ad43b9811d1ada04646e58e97023e3b3c07f80e50b3a09a476e8c7f1906101c76d90651dc635fc7dc89989aff06fc0e18e7b025a4b32641c6b70d861ae46b68067082a3ce42e48ecd24a23ee491681c30a0e39ea63fc11f1d9e04646e5811d1ada31dc35b86c30b3a09a435c80671d2e03fc49e8e690b923b349288fb9245a06fc0e1916f1cf531f613f89998b923b32134cf610d7a1cec35b86c30d6a1c7408e8d6d1d2e04646e5811f1d9e039425085c91d9a0ac47dc827f223206fc0e182690716266473d83351cd206d22cec6b70d8604646e5811f1d9e3b7c63e8edd0b3a0fec76d843b229e496c13d827f1d5e5284766459d9dbe31f42ce8edc98fb1ad43b9811d1ada019c08c8dcb012a3a5c08f8ecf08e652fca79907f098a160c76c90e31dc5167676f86bb0e121adc3618c77023a) (ReplayFast.packedGroup 6 0x3b6c0008f4b06da25c42c58ee11b4a1504275800d1ada554c35a876723263b7c241944f0a910db67718f4b0ca23a5c24b8edb001a00042a8836d1dba3d8476f83af08ea16746b68045021201ec5cb86b509d61d9c7e8841f1dc210cc252459d92e2061472c84c714b5125e24b8edd0b3a3b8c2628a5a8b3b2e8c7a584971dba296c2658e59040e35922c5cf4b2256081c9a5452fa5ca39ea282c00d08aa11246e580ad1dbd13967e694be892f0184851448f94b2422452f446180c204b4230947302b11186030815510da064a21fc4c721ca3b8a169c00d2aa61afc3cc8db905a50d062658341030a39621a3c46121261ab21a0c4c509963b8c81c8e58862f155474b42d39ec23b7a13cc4031ad908be000821b88f212a20a9cf6b09c904e60c28f3a815f3f5473d40adaa72429a006c00d1d2d01c6a7a8edc809309ec806400d82de00040c18d6d001a39640b890511c39007621e8d84801b00340bf8e1c801b060c6b680010fa5001e21c84928003038400e86231d2e00046e581151ada01240df800702de05f470e805902a5001e0008dcb022a35b403381171d9e001c7718e9703e202b47708553001a11c400e80ff01ca02bc766807104f6471439c86b50d763b643848d59043a39ec16a906e815f019c0f8847124a21ae48e240718002372c08a8d6d00ce045c76780071dc63a5c0f880ad1dc2154c238801d0c4e188c31480ff01ce336411c827925ba0d0473d8ed9012e0e347df4049800201c46e54001800e3b8c74b81f1015a3b842a9847101fe025409c84930f261e443cb86c30e12086c9198219015605bc0008049007e02247578d6d20fa3b3c16980ae8437086c70e8e97001a03940df81c30f7104e60568ee1087a04e476d421b815a3b840038ee31d2e154c23880ff008e071c03c8edb027250340554139801a02b477080e9086610e49308ede825f408c89b400d89d6003409c8e7b025e372c0d0c1c31d2d04be00e84eb027239ec00681bf1d2e070470e812f2b2504e600681bf003a039409c82f10369003674b80ad1dc2001c7718471003a03fc2a981f1001a3b6418b8e59034214b43ad870b02f208620d0c007098e3b8a03cc43d281a436a006c0071dc607c40568ee10aa601c46e5801d01fe03940068219246605bc1c68ecf0236363c09a816c801b001c77181f1015a3b842a9809508e203fc381870b0f32124c21c8edf0b920ae4006877f00da3b72038c0ad1dc2001c771801d01fe045408b8d6d1d9e3a5c033855300e20c5c76c83a1071a0ad491987030342157c4684071815a3b840038ee31d2e154c08a80ff1cb2363c6c187070d7203c2003c01d015a3b8407f8e970e3e001c76d80711ada2f1c6a680450d6a1adc35d86ed0d861c241a38e7b0436436c03c82191b96153408b8f7d1d9e13ac1c6819f1db204a42c5421b845e372c74b83471cf6070470e801d025e086cac94347800e3b6c0568071178e35b46a686b50ece086c00e8ee101ca04e40db916f0a0908be0038edb015a01c45e38d6d1a9a1ad43b3821b1d2e007477080e503861fd473d8edf027206dc275919280e3086c74b801d022a372c03881c3038e39ec70e8139010b014c0ad4071800e3b6c0568ee1022a372c10d801d1d2e1c7c86d86c10dda021418b92811f8639640388e7a810b046c10d801d0c46021404394448437001c76d801d1d2e1c7c0568ee101fe06fc117811b022a3b3c6e590db0d8e1c2418a8ed9071a155410d422f845e39ec0df80071db6007474b871f015a3b8407f8d6d178e353402291170d6a1aec03c8dcb0dda1c2408b82191d9e15341c68f7d1db213ac18b819f048304a472c422f837e001c76d801d1d2e1c7c31386230c5202b477080ff01ce33641178d6d178e019c6a691170d72372c08b843f016602d476792dd24aa3b3476f846d24a108be0df80071db6007474b871f0c4e188c0568ee101fe039466c811b022a3b3c6e5804b087a436c24b86c70e120c5476c838d056a086c10b816f091e212c2ce8710810b3b3c74b8ed907422742003c0851ada04546e5811b1d9e007474b871f015a3b8407f80e50aaa08bc0df81c30fea39ec76f849721a611b48068335068e000400391ff1d9908be11780851ada04546e5801d1d2e1c7c0568ee121ae1c2c3cc852f04820ed41db8edd1dbe10e487f452f815a3b841178e97003a1c7c86b87050d8615540428d6d022a372c08d8ecf01fe43ec055852f08720edc76f471f83de07b476c858b862e3962120c1151b960074311862901c2336402480471d5e38740979048845f3a5c00e86270c46039466c816f02f2212c72c40859d2e007431180ad1dc203a40728077178e162c72c81ed032615543f38edd076a3dd41fe865f01e21aec35f87090f3240a40df871f1dbe1fd46e5808508a608bc4a68241127d1fd60e387f48e3f02b4770846d0e3d1f9e26587e6810b0074074808524c604bc09c84eb1c3a21666208e7a8b1701dc00e8135206e065400e8135062e3b6474b858b037e56322c5c1ef015a43b4770452f803a039c070827b050a09fc7578ecd045e018c88382788a0b13ac2824497803a189c311862901ce336413d827f092d14168c98ede892f4b7476640f1a38a35b202bc5550306418c3d3401d8a5e35b474b8183238a02b477080f11b96216476d805d0a5e35b474b81830aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c0df800d04361de4363807f21b602ac76e8ee1086610ec76f8f4109d608bc73d81f306d508be23d81bf000249547718e97227609e4253421b837e001c2a6800d02ab1c246c18e9680ff0eb4025854d001a53041f294bf1dc2036c76f8e9721f609ec16f8c7d1d9d001e006800119b20db400381551db601fc10d81bf045e10cc2278dcb00960c5c6b684030fa63b7472c84cb092e02ac36286c10dca353c7ea8ee31cf6074c8be868b0895125e003822f00fe113c6e5845782063a5a18bd0a70202444a117c007045e01fa13fd165165d086e03f80070002086c227887a8437086c6b680011d2e0db400384031dba1f4c72c84cb081a267c9ff8a851eaa0844525421b9b96001c03f847904360034003807f08f200042548433241a09ec3ea421b9b96003485386b70d86000475784a90866483492d827b05063b3c8268fd880ff055476d800100fe1f4c6b68045062e09fc6e5800100fe1f4c6b681551db63b7c1d786b50d761d9c384821b040e07fc7718e971cf652e44bb81bf086621ea10dc27f1b9601fc1c2821b0002001c03f87d302aa0db420a847b04fe372c8e384571ada3b6c66c81bf03b23a5c340913b0da23b8a1c2c12b2b2509fe10d8ee50cb6000403f87d302aa0db420a8d6d1db63b7c1d78007001a4454080843b241a4a1413d85771d5e017c8168e971d9a070c13f8e7b1d9e07fc16187ee8437000403f87d31ada055476d8edf075e001c1b6800d08023b74239821b1b96429c21d80ad0d6a13143b38ee3083e11f4103912c84373b7c1b6800708023b7423981551db6000403f87d31ada0114033809b013a086c0df81d11d2e39ec08487a7227607ac35a8ee30efe11f41038321855e03f210dc059209e01fe76f81551db6001c1b68e59043610042068edd1ada132c02294bf0efa1afc03f421b9dbe055476d8ee504360164029805f1b9635b475785771cdd086e72c800706da086c26384cb1dc63b7423e84030642064c36685311ea60fe2190cd6d1dbe055476d8007001a06fc88a8dcb08ae07440c985310fee4f3c32f421b9cb23b7c10d836d000e100c76e94bf0ef23dc47388e968437396476f81551db600346b6804504360c5c35a86e31faa14ba18bcd6d00ff003403f421b82aa3b6c022800d037e44546e581d11d2e39ec7b387a682ab001c1b6800d08120fec6b68edd02aa3964265821b1dbe02b4a5f8dcb0ef2416c7b881d1015d086e6b68edd1cb2132c282822e82ab001c00081550892086a0aac00106da001c74b83fb1dba10246b6800d1dbe05540ff8321037e074418b8dcb1dc6429c23e86b50a861d9c275906b21890c860ff800d20b645046e580ad098a3b8c708912a82ab0db400384071d2e04ac0308e7b0642416c0aa8dcb03861d644b1432180020db400384071dca196c74b83fb1dba3b7c2048d6d037e0c5c771847d040e03f42a18549070a145c8ba8510862f131427294b8800f3b8418b800680f310e46e5400780f23b6c770836d001a000474b8111000e0ffc20587d31dba3b9472c84cb08de004c0f682af00ae1c0c94b85f7071607ee97b8ece80af1dcc37183e5002e058a003cee11d2e044402b8ee300f23b6c030800d1ada07ec15e8dcb0642429c22e81930d7e081c3cc8d7f1dbe11b400342bd8222000443d843308a63b7c23684930f2a1e4c35c87810f4e0026004842083f735b47708e970222015c77180791db600340df845d1b96074473d81eb21ae1c2435d90471d5e07ec72c81930fce0af476e93fd076a43da22ec111001a00fc85386b70d761b0c38480ab23a23f6c219869083f706fc6b680571dc601e476d8ee1001a000466c81d103b2117473d81eb21ae1c1c382870b0d721bbc3cc87a7000a067c2758f6f1ef63b7487f84332062093c60582e92875015e770800100ae06fc0fd8e590fa635b474b81f121d907ee02b81bf1dc200340fd84c70b1635b424b86e302c63a5c002868e8b17015c0df8ee100f23b6c1b6800d07fe3b742c58e9680af015c74b4497801a125a2cac3fd1dc9125e08686b50101015e77080571cb2131c20cc54f15090c8600693d318fe24b202bc1f11dc20444238854f00f23b6c00680010fa635b40338321092610cc8b18dcb012a00fc85380570d6a0e2c24b80888643044400681658f2a1ae404040799dc2003400083211dc6153c2388e9700f239643e98d6d2aa644ec35f81bf0f32129478d407983e20444238854f001a131c03c8e7b02524a247d786eb037e1e64252849280f3003403c84a509261e54372816480f306fc0e880791b950c8674b83c71dc20db4006800119b215541908e59040e1f4c6b684110832554c7bd84870d6a1aec27585490ece1c2467b8f4b0d5a3b7c47e8e7b077a53642818fdb0b2a372c02c91cc86433b842aa81110e3e12941908e7b025a080c8b78757036d0c8600687391dc215547ed8dcb0e2235b40af8f5b06411ce6770871f094a0db43888d6d0aaa044466c87070e0a1c2c7f386c30f3253042498edd08da101476f8ee50bee3b3c2d5904d04f644dc6e591292b251c7e0f68ee1001a06fc86b87070e0a1b9436190db1b9607447e58e7a8e23057c7708555001a01dc0c989468d5b121c2cb82032bb63b7a2cecf732169162e08885531a9e1c0c6c144a5800210cc21e887b1b95125e15782d505ce3b3a1b6cba3092e) (ReplayFast.packedGroup 6 0x14006800110f6372c00d8edf0876022c72c92f11ada445485380ad0d6a13143b38ee3218a3a5c10387ba8117006c76f84730002001443d8dcb00123b6c21d800d099643f405690690ef235b42758f7120a23f5473d812d115e05a40dd401b8002001443d8dcb07c6001c2a6800d00f23964265801b245a3a5c045953d1cf5022e4bd8fda80f3002476d8005001a4bc46b690a70d6a1dcc8328ee3296e09e200dc00500123b6c003854d001a132c87e87791ee21e947ea84e71cf6035c09692f88027002476d8005000e1534000846f094a041c00d84931ada1e543e98fe729823962004c0070026144c0048edd00f23b7c79c84510abd01e60008473076201e46b687d31cb2132c74b83f307c901e623980050002004c22d8dcb000e003485380ad0d7e13143cc8ee301e2156477040578f0a3962009c0131dc23cfc6b6800520b6372c0048edd00c2003485386b50dc6056c095812d1cb239ec2658fd48027002476e8005001a000423780130f2a1e4435c808b1dbe01e46e590a71ada1f4c72c8e97099607b402b407988a621ea009c0091dba01e42378061000e15340098d6d021a124c21983de8027002476e846f091a001c2a6800d00021f4c72c93451d2e132c00981ed02220abc02b8703252e0b540fd407988de001400083b71dbe022c3ca80f11ada21b41ea8e9722c601e487f40f1800e1534086815500f2124a045c005000e15340068fe70d7252fc1a08d6d214e3a5c15e8dca8013018400083b5001235b41ff808b030a396421f8a5a80130024a7a8ee0801300246e580f1000e048c21984391dbe028c2408f41091a00041ce8ee50bee3b3c16180fd0a6e403a091c00d214e1afc3cc86bb0e12040400280070a9a124c238846d1dc63b7c8b7822f1cf50026002800d000221ec82d845308663b8476f846d024635b408681550f2a1e4c35c8781001201ea091c06100020ffc04640f1876a0014003854d001a0004091812b025a396473d81f301e2372c43d905b1dc204e421f81630dd61e640aa886d1ad90556002905b1dc2000443d80070a9a04340254139801a0ffc6b6810d02ca012a078c12b1cb204b473d83b501e20ffc1fd8d6d1dc206841b640f1825639640968e7b03e6048c003854d001a10fc0b186e50e0e08ba00dc005000e153400684a52aa6412c78d4005800e00146e5819d001a03c476d801b1dc23a5c0e88e7b03d615340df811104321c1c35c95531ada1c2c3cc8fe70e06157c09c81551dba0d0485a415582aa3d0424984351dbd04e600680f11db6006c77080051b963a5c0e88e7b03d6001c2a681bf0222086438386b92aa635b438286ef000213aca86813882ab11b40aa8ede833b00340788edb00363b840028dcb1d2e074473d81eb000e15340df811104321c1c35c95531ada1c0c2af8fc502ab3d6c2e48ed9033a3b3200dc0f11db600146e58e9703a239ec0f58007037e1534006801b1ada011408494a50431006e0028dcb03a239ec0ec8059037e001c000801b08f6100c04581851cb2129c094854d19b2113c22c8edf0ab63b8c27684c708ea1eda00dc0051b96074473d81d9000e146c66c8edd0036113c24d84591dbe156c771850f098a2e4a00dc0f11db60eb403680051b963a5c0e88e7b03d6025c0ec8059037e001c0008cd9018a055414f829b23d6156c7578ecd1dc6013c11190650eea006c3e9824082ab09ec2a6800d00023364767810f04321c1c7f3870f20ca3b8c150847d0ab63abc2538297009e10347668ee504464332078c0051b963a5c0e88e7b03d606fc00380f129ea0554134cf3f1ad905562a6800d0212086438387090d7205548238eae82ab429422a8cd92b620a541508ecf1d9a48b487840f1800a372c74b81d11cf607ac0df80070a9a0034770811104321c1c35c80f11dc209a476e846f1d2e001c2a6800d037e0444000815484d3000413495c91ad909a60028dcb1d2e074473d81eb000e153400681bf1dc20444875404b8866114c1348492800b001c0df854d00963b6c0028d6d1d2e0fd4770844b82020034853845d0d763b8c384882a87eb0fd473d8e97000a35b4003809f020206fc2a6800d0002429c35b86bb0d861c2410c94b903de3b8c76c847d07363c7c7668fb91d9d0fd674b80051ada001c2a6800d1fb61c1c35c90a686db07cc01f800d062e429c21984390d6a3b7c376950d06d713ac91f40059d2e0014770800700963b6c22b8001037e1534006855f00fe3b742378155815e04e63e98e58815f07b46c184cb00ae1c0a03fc3ff21cd0016003804b1db6115c00081bf0a9a003420481391cb23a5c6c187070dca001476e83b508c210fc057400580963b6c09c8e59037e0034003854d08ae102474b8d830e0a1b0c38386e503da00042658163000a02ac219847f094d012e22b800100fe3964025815504f339ec003854d001a429c35d8709045f3f6c74b404b80fe396409581bf000207fc0e98e97009610f421d8ee11dbe3f743e98d6d22763b8c2838fa9043709d49cc404b80960034000831702ab1f4c6b6407f809606fc003854d001a01fc26584c71dba3b8c0aa8e971b061c1436180ab086610ec92a8ede82ab012c0df80070a9a003410d843301560554363421b9cf6001c02581bf001a086c47780aa8437057c1fa851b08763b7c7a094d910de2f9a03fc00707ea)) (q (ReplayFast.packedGroup 6 0x8476d80d7021606d425f89e71d9e0d542ef934723e905960788cd9000200a46e580471dc6113c051841b27da3a5c0f880cf02aa35b4084801282ab0abc0289489007609ec136821f1d9a099ca1a8168819f15440028e1d001a0eac1db83bd1db63b7425f84c5019d03c666c80010052372c0238ee3089e11e40028e1d001a498c7a084311db63b741d592b51d2d011e22780a30a0e080c1b394af004a075406285df0ab617a47fc4029800a387400080a5008e3a5c08181c702aa007477180291cf6141c1018f391fba3b6c25f80f11cb24ee42a6859681e3141ca5b8165037a0d5c8a6929e80533a5c0aa8ee3000a38740e3801d024e07ac0b18207030a1b7462180f11db61c1479c86ef00510616383818482ab106c0ce80051c3a003408181f1038e154400e8219015a1c1c76d8fe720ca05520cecd6d0202004a042c0051c3a113c7b083fb0802100c76d8ee51ada12fc0858ecf05d23abc2bb8a7a80273b7c0028e1d1ada010400680131dc2153c03d86b50ee6041c0428edb20ca3b74169859929b1041e2428ede810b004c770854f1ada11c400680051c3a010403d86bf0f32124c219926109d60f646b68ee1000a3874006804100f61ad437190711cb202ac3da87730a9e11c40428edd082e13142d2806f07d614b429583b303fa1622042c0850b2902ae0028e1d03fe216474b40139ada000423c80130952001470e8041001a10cc2278dcb062e071c74b40138a9a001470e8d6d0082003403d86b50d761dcc37187b50f4a41c472c80ab1db612fc83284e91dba0ef488680128157153479c84eb0a3e028c0008fb707f63b7491684c50a5a07f484c8ed88093001470e8041001a11e423d8edf1dba1314a9c807a803b01246b6801d000a387405581271cf63b84023800d062e10cc21c8edf076e0d9c771819d1d2d012600e8107000a387405581251cb2049c73d81ff1dc2011c000909d1dca3a5c2aa85f71d9e16ac1618edf00920b8a083c0a500023abc083827b05060a148f18ece820f3b840028e1d008e02ac0938e7b013e00340008e970aaa43ec0f781f11db2420477140ab800a3874023800d003a02ac6b6880304f60c5c219825304f6029400081a123c60a0a055c01d000257240558433003a07cc1db8b2681573b8476e8107000a387402380ab0d961e640fdd0ff1d2d07ce7708107000a3874023800d1dbe10e405586c50dba053400e800d000a38740238ee11dbe10e418b8d6d020e02ac365879908da000424984cf22be572476e401d9dc23b6c00680051c3a436c36286dd020e12fc8648017003906866b68eaf001a50ac767419d800a38740e385530895059699f95b9037903c60028e1d0382049c0068165219203c46b6418580023f7423c80051c3a1bc484b81851d9e3f641608d8c830b001470e812703d61bc40cf84eb001a043c10c854d08f215442a18ee282d3003416182cf1d9e048c76c4165800a38740f58c451dc204244c28edb1e7213ac620416383d6001470e81271cb2058c6b6810921be26143788edb033e13ac79c4163800a064472c8e1d024e003479d8edb21921b64371928302ab57ac76e4123821e41e2078cedb015b0edc2248b268117001470e812708ee003426287b709d63ce476d8079a0ca4f6c86440078002001cae48007076a01e47ba84870abd01e67708d6d021a001470e8041001a0ff403d8ee50d761c2403c80858cb600042fb82551d9d01e62a6855f00af001470e800d040e080c72c8e971cf607046c14013a8063b92004d553209636e2003c0051c3a3b6c0268ee1000212fc0038e59024a3a5c2af81ed090e26340e381c11b9639ec10191470ace1a6400440079db63b840028e1d097e01342af8487040e001c28d85670ce61a640f080098a9613ac28392671dbd001e2af8e971db6001470e84bf000e065400489d7080a3b94330940313cd002610380051c3a00040e381c11b9639ec02880c3228e52dc1a34007800a387400694671256070473d4005800a002476d80571cb204ac0038ee1094a4bc46b6812300f1001e00380571cb204ac00292f1011635b2003c0131dba11ec0038f75000a3d42003c6b70ed6004c76e80091db6001400380010806126c2008d6d10f63b9433080451b9602141d583bd07e23b7c21d8f81079d02160098edd08023b9432d80070cc2126c02b8e590256002476d800519b2021431486231f363abc06b8577154502160098edd00020014003849b10f6372c2008ee50cb61aec384847b00ae39642a6800d1d2e3f6c73d9141010a43dc327944c810b015c72c80071f6604ac0ff952b000a45042b086730435015e02b80131dba3364894405782be001402b8e7b015a02146b640d981b23b92056ce9700123b6c00280070a9a003403b801b03261aec3848fdb0e46372a045c005001a429c03cd5931b95015e02b815f00263b7400280070002157c03c819302ad01e602994d680af027c0af806900263b740048edb000a0004243820322de22bc07e8edf09d60abc04d81571d2e064c0f68053011a100c770846d022225fa00dc0450f4d004e00280131b96006c1c28e588037006c00080050026372c9d585e1000e14640048edb001a132c52d849b1dc2117c2ce8e7b025a45bc2af40138036001c0098ee10936015c00d80070012029428c80790bba119a00dc0091db6) (ReplayFast.packedGroup 6 0x3b7c0248edb075e002c0028e1d001a296c20192b51db9015e7b886bb000a496470e40498016001470e80491cb2015ca1c8f710d763cfc92c8d6c80af1334038404980ae3cfc6b680791cf6027c0ff810900ce001c76f800b08ea07c404d800d000215440248321089901e66b680051c3a001c76f800b09da3102034c0410f4e3fd48144057800a38740df81c720b6372a005c0071dbe3b8c005847308da3b747708057297a3b6a02bcee3000e3b7c005846d1dc2001470e80571ada01043d386bb0e121adc3b586b50e3a036c2358001097e0ebc1e68433087610746e58c41013a39ec10184f301fa04f476681691d9e06fc8de936b1d5d015e77180071dbe002c2398edd08da3b840028e1d0806439c76d84bf21ea397c7a98ee528062e42014c0051c3a12fc0038edf001a39640c8812524d202146e5400b80523b640f78ee3000e3b7c04d80051c3a00040058d6d008204243d380a90d6e1aec15a82b90d861c2476784f3015a015c1018dcb0aaa39ec1498ee1038226148528eda801700a476c8ee3000e3b7c0028e1d00023364046800b00f20ad415c8ecf09e61b4c10182071d5e39ec0c88127038201a43738f3b1dca3b6c2bb83af18864ab43b886e080d3001470e8ee3000200a476c808d001601e415c84f3040639ec0e08127040e39640f7800d1dc215544c680af1db601fc76e400b9dc6001c76f80051c3a01a4005806d1cb23b7406c8ee100fe3b6c25f8435011503660368edd000a3874a5e84031db612fc46d408d9dc6001470e800d0222040c0878ee11b963b3c04e813d25ea080c1038ee52246064479f8eaf1db615dc25f897880f33b8c24580291db207bc0038edf0136001470e800d00023fa4367877f0eda1b0c38180ad1b9602740288079037e07040618e7b0866080c07e82c31d9e0e3410e854d0aaa02347708f3508123b744c78eda80f307bc0038edf01361b3c361877f0e0602b46e58fe90eda00347e0812321ae15347678ee104964bd42048ee500f23b6a056c1ef000a387400681c7003a455c091821704f63b3c1c582de8153019c7d687a6809706fc02591628117001c76f83af000a3874026800d079a1da43b787670dbe107c0a684eb037e070499f8e7a810b10ec6de4079800e3b7c1d780051c3a12fc02692ad079a15dc21982e91d5d011e03381091f5a006a014cee3000e3b7c0028e1d000200a476d804d097e0ebc03c8d6d00361adc3b583cd0876011a03cc0051c3a00a476d84bf1dc6001c76f800d00023d6c8408dcb013e10ec6de81271cf500a603c82690212001470e80411dc60824000807908fa441476687a70d6e1b0c0148dcb038e02a47dc827b1d9e0b048984029800200a203ccee300020074023cdcb00530274840401d800a38740e3801c802750fc2a040078052372c009805100f2001c76d845307fe0f6a003c007037e01e41de8481008e39ec06c8ee303ee001470e81270052372c00690c90db21bb40cf84eb0862113c770898d1d2d001e03c80291b96004c02880d91dc6011c73d80051c3a003400080c3089e114c7708edb0a9e12fc04284e90ca2001c0aa8962810b001470e8127001a1e847da8155219101e60148dcb0026014406c8ee3000a38740008edd098a01e40618433089e114c7708edb216a557c4c7407981b23b8c76e84c5245a004c0028e1d008e39ec09380291b9600340df80791db6114c0568ee10a9e0dac3db401381b23b8c0238e7b0052372c20d80011ada004c078810b1dc23b3c23c844f010a0ba476e8107037e55840454107898a001470e800d20b6035c76d84bf02a6419206cc0051c3a011c73d81270052372c083844f08a63b8476d80d91ada04340aa86da81b3041c0148dcb08a63b6c2278ee10866001470e80d91dba263c3b6879503f5036608380291b96053c05f80051c3a114c76d84bf009a10cc0238e7b024e003406c8eaf02c643244eb86e1080a1dc4772857707a5058e0028e1d02ab070474b40d9820e00a46e5814f017e113c77080011fd6411406c414f800a00a46e5810708a63b6c0008e1d008e39ec0938433089e3b840a781550181053e0028e1d097e0134006805100b635b475795530d6e1dac7da83d3284e053a083c0051c3a120c0238e7b0052372c083802500a210c46b684eb18823a5a083c1071db600a46e58001018605560df8e97000a38740238e7b024e003486486dd03d626347708185040e058a083c0291b9601741db83de819f008417c918f0181011e0238ee30a0e080c05180010bd24172023c0471dc200a46e5841b000a3874006854f01e2059474b81f1019e044410c87070dca41c472c81ff0266067476d8453020e028c000815501f90676088854f001a07c410c87070dba1c0c051841b000a38740008c430016003c0838321011105960148dcb0836011c77080f100a2153c23880a3000a387400081bf228a10cc2298edb009a12fc0b284930f2a3f9c372876d20ca41c41e68edd1cb20eac240914110a64734a264165808e3b840888e9681e335b40868012808f00a46e5841b0002336422780471dc603c40df91451ada004c0848e9681e303c42848cd9000200a46e580471dc6113c0b2945b228a416c74b8d6d22763b6a0b2c0f10a02001466c80010052372c0238ee3089e11e420d8e1d1fba05948a280c32602416c9b58d6d0026))) (q (q (ReplayFast.packedGroup 6 0x4eca092c5d115cd0446332866b0ea64754a3591950a5208a43e5410d8ce619c41724107820e176412282d7051a18d47b28303038e4fca083c2450bb24c5a078c2d714ad036e82c900f023e44747ec939881b34e5c1bf82f1258e04dc4ae40cda33a1234a6e40c58a32365a060c1490ac502be1789270815b2b045788363159502ae9328aa481535474661409f8f922522046c36f24ed022e340861d0691021633c862a80ff142478a407986fe0bc41a840718b5237ca02cc5d100e20162037c35926ed01662e8805900de23e45c78bf30a321302037c5d100b22e3c5f984d10a32241c260405980de174402c8be524460d7c8568ff080b301e4a0185d100de2dbc5c78bf3294613447ab9003164227bc29a805880f3500c2e8806f009a46cc0a88b6f294613444dc805980b22d42038cb8f24fe2fca037c5d50ba22acc56a804d0ca2002ca87802f157e01bc4db814915b63e8c93f8ba880df00bc55f832d2a1e21cc28e835b15da400c7d187eb027e37dc0f3835f016a442c1d040698e96012a02cc273157a0d544b2805786be488a026c5d11305012e28e835d017e07945d54049a5221dea023c0b9055100a628c9346803b1f6c995401985ae288200bc5d116bd002e00c80170012002c5138615142100660058009002e134450786151449005e12782e11cea005c74a8c190012002c00e85bb002e39d42da824f12060e543af87ed2006194c30193e7097a00349d793eb0baa17bc57640179cea0b8400b8333129205fc0c181791c4635bc7ef8e5a802f00742dd85b50b0639d40058009049e0b840148047009235a402587a70d6a1adc3b98fc90ed6005c7288311030e0c347568e131d720aec12d8019255a3aec20383fd1d7e1f8c75e40178f4e1adc3b586b50dc63fcc738911f002e3af426883fd07a23aea025c04500823aec709840707fa061c75f8ebd0fce3942024c9030092285c1218a2c8093011c2c18049031e0c44186804b02121e9c12e86b70d76386c768876b0e1207bc0268ed7080e100476992ab1da901360b7824f091a155486b84bd037e0704914800d0abe17bc28f804c809705bc1278d511ad635c411081ef0576096c38987170ed61c240258d770aaa435c25e81bf001a157c2b3851f0d32013678c8a008097101c2008d73255635d2024c04901fe04440818109042a35dc6a584bd00b2126c0624049808e061c2c185910092356c6ba85931ce2132c6b586e90dd608847d8877d261a096a024c5830f4e097435a86e30b26395c7388ed4808f160c1278eb71ade042412e8593000100a600e85bb0b6a160c73a824f05c2102c206840500523adc7788ef71de6013c962885f075a375c3ba90d1291100a600e85bb081639d4170818b031200a46f48e5d097e29ea014c2e1003a16ec2028e750316103420585b50b0600a40b086eb0efa011c0058c192315011e6818d0d10be341a014ce251c4e38a41f9885e803b39d4005800905c2344c5dc89a8801b146428d80d68017500c004ca1b05c24a4c127951d0012330457591b1183219ac1438b4314aa1d94398874704c629046f990c3051a0c0c178835f038e0d241ab89a680132a8c170824f252654746608aeb1a9228c2003c05303160562002c9351be624ea000ce97005200746e580470002019c6294001801600a477085530222001c76f847503e2026c0028e1d001a01247f486cf1f821b947f281bf038239ec02680091db6002c0028e1d076a00048388e5880030004014801d1b96002476d805d018209ec04e8133267e450401d89e3066a0d1410f90191d9901260048edb008e012472c804b2662013676e80071dbe0ec47f380291dc201fc037404b805200746e580091db6017404e800b1dc2154c08881f10a3e001c0028e1d001a00043838219043a06fc0e082d50182116c73d8ecf05260a6c099933f28aa08f42854049855e00a40058ee10aa604440f8800d00020124767804b0dca1c1c7de404b800a387409280091db6011c005800d25864cc476e4049800a387409280091db6002c0148ee10aa604440f8800d0bee0b54772821d073a1c1c76e86e5258500260238029003a372c0058ee10aa6001c76f800d0012314a023c00b00523b842a98111000e3b7c23a80051c3a011c76d804d075e10d424987950eda52c2023c0491dba00a400e8dcb00163b842a981f1000a387400083ff1ada01a409c8046809300a400e8dcb00163b842a9811103e2001c76f800d00020ec40248edb098a01bc3bc8fe70e121e5402590d68093001c76f83b1001600a47708553022211d421a84930f2a01fc7f3806e808f06fc8b1402980ae001c76f80491db6002c23a81f10136001470e80471ada01c473d8085005201e452d4085800e3b7c04d80491db6002c23a81f100ae011c6b680051c3a12fc1d7800d0806294c76e407983fe147c0038cd9098a3b7423d90d907ee0efc2b79363290a1612038c127038213b462192b117f9015e005800100e2015c6b6807900fe548476e407f898a002a03cc4030109015e03882af0016015c03f8079010b131476e4079800a3874000847b08023b94838865b1cb201e407e407f809201dc03f4079800e3b7c0ff94c7015501c6066807100f235b203fcedb000a38740068195097e25aa03cc0051c3a012476d804d0016003403d86bb0f4a15448e54071800e) (ReplayFast.packedGroup 6 0xe7420686591936152c30f850717110ef60998f22876b146c34e856106ae0ed40ec9489233600841ce82071e450e760c78b73073a24da1dac097012a02641d9cda90b9236ba1d7c51b29b90eae34e8fef06df21441b790f306ae0e744328147066a22d21cec0950132208c40f8821070b170c1c1c74f03be06821b9cf9d10fd0dbe063944686db025c04a917f039a051449b436ba2d21ea48bf4367a2fe22b21a8c5df04e62cda1a3d16911f50d062e188ac866b1d342e1432f812e026c8b48f1311d90c963c692108643164c9f14317818e49e2183c651001509b6137826d016614fc29e43019632134c59242f986ea4f5a0d8c1b1145503b605080a301da03bc88142ef93ba2dac1088bc085d3047c25185e1161d0b969cd82a485c725944aa834c85bf40d415642d380720af62ef857304e20af2162c03b220e54da160d29b22910af68f785cc84ab359c12a42b99f2a0bb452042af80c6015420842a1802e027a14cd02707510a5e6358680851b08ac725428987964b3a141c40525a909e6872848721ee16c43fd426982ae096e84f8df484ab357c0c18e4e84a71cd4307824684972dcc0024243a13e42ec1564241855a01547f1423da622402a117c5d10601088e82683a083d70d549d993b126ca080ca3141b19ffe28f20cac49b02ab1a649e3411d823a24a44a9821112ad04764da8ac7135903ae7fe8a3c8027004c21985d30922135429286430d06153488d86b3095a203c408863109ae1ac43e185fd0aae03ac6a0929f08fe17c42548583023a30ec86785af0d7903ae0df91f92796122c2a48203194207040e18c7510f63152009c013032a06fc0d881eb02aa088c075822f1f3a2e0a075c5dd0d06153428a842b092a36d41eb8625033a45ec0758443230a133c5b8422382aa004c331858f099e202c4e68be082ab05540d881eb0b6219240ca85dd220215b40df83350cc6088c215842706260b1414c82630b460fec88d8659256e202c34f80a50e5227349a18ac91cea0a22111c1b103d6088c0cc9000844716c432484d71ea6196434f833112d107ae0d885250c86088c53086310ba207ac7af83631f3a2d92117c6310ba207ac2678bd6844706c431b81950bba06fc19a86830a9a145421582231b6a1894313861f22f64f2c7a487a2844710ac28a86370bba15b42f28649208218a43d184ab1d6a53820d8c54d1746065400984d5154e15b40df85250c861a0c2a681b10a82088c40584d70e8208bc31885d103d62a52117c35f037e0cd4604899116ba0664327832d1d1634940dd91590649088e26a86630f562734a538c08836317748808427183206c2009c1950b061ef4305880b0f56529c2678bd5037e1a0c2a68515085636d4312917b0916004a0cac22f1f3a0654111822f047a163c5b485b10eb2135c4b3423d8cc6202c40989cd0eca47245b34195832a05545b1422f89aa133c5d842238c16133c5d742198c92507a0aec35d01e5053ea01865280d318d43c18b430cd60b4411f875328ee0a9200bc79f028a051c4cb4005928200144a684d112850016002894915de250449f85d7126e18dc00b8223129615a441485790cc61994333860d2b12253c4a289392472145c1ab869701e6027a00bc64b1e4a0862002c005129a2524a018069128212fc00b4069929200144a689372806174458d400580d224ec49b89490c6218dc00289470a321a740a7894f0cc605746cb893906c615fc49391a3257105760a7894f0cc600144a3869d0c6e24dc4a48631126a027c2ec8b430d4e24e47c78f2d2b120c0a002c14f00d224ec49b8949129e198c002892702ba041c49a415d80d200140ae892684534aec1c8415d929e198c49d89490c6217448b5835f06c642b449c4005929217444a7866300d224ec49b89490c621a9c3ff8f8f03be057449c8357000a4aec2dc4005927624dc4a48631126a027c0028f1127060bf20aec663126e0d8c5a185b9013d053e31b893712921a5c0a78f2d074e24e449a809f045d053e49b8949124e053c49c866705da174449b94751281053e49b8949029e0574332860d128a20142f1893505de252a0aec9371292326c2d28d49047e2b3404f414f8ba22522034c15d129a08a44a78069029e24d2034c15d129a08a44a7823d127218dc0348a1e847b24dc4a48245045f17645a1422982ba25344a4822f126a027c2ec893707da08a2117c15d129a46144a283590bc201a44938029128256244a384b10a4624dc1f690af127105764a4940302ba36644a7415da806252401785e31272252c3338b9880d324dc4a4815d129a500c0348615126901a60ae894d005e24e4a01893706e6253c80192311f461fac11f813f00d108a65a1893884470864a108162843719949124219928e25042678942842f12cc293910f266a202c3e387ab10324c1a091c1ef024502368ec808c808f0d7402342158bbe4a520e3c61f038d07ee5fd948c83ef1c9c4f540eb806a03aa0f9c2011ab107ae3328e6683cb169c54d41c78c3236420dac30727a906862ea9180833f15c41c1419d8ada30320b1c48f02c60674879893c833b29642698a5a832b3e740b1418586c632e20b4c5d302cb18bc6c541639eda298a0b0c04300e644d20aac21124f9054ea019002829f0cbc7c3414d83323e148ca41398bba1f5c08c91fa824f0dfc17893bd227a)) (q (ReplayFast.packedGroup 6 0x6f4291809701320cf43a7878b03e623342159191118d07ce04b8099067a1d3c0ef8095034106f604b80950132235c44d81bd118906760158003033a221429280d083ab3a6c77541bd87060cf20d5c0950132235c44d88c5070a22c20d3c81f05ae208a0d2c44f2335034604b80950132234448f8a3d112a0e0c8ca402b8056121406881a526a24bac2e48387012603f404b809920be3a0408a8117061a0c2c6b041a581a200ac0018097013217243498e6b0132025c741809701320b840d38e7e8323227c2ea898081a300ac2e4802b0322165c3238637012a02649a8820125d2373418285c50c5500ae34b80030c6e00ac068809b012e06943498e931ce6154443841a5800600ac04b809b034a3a348158e731d0e069e1c6885a834b000c01581918d2e18dc068c1d503ae0e72015c6470c6e026c04a80991ba636bc0159351193e17042e392da8057191c04a809b0132374c6d786371f1253dc11c88571bca178c6ee8ea1061a378c6d184cd10d5000e31b809b012a026400180d1005606440d28dd31b5e069c9a8946503e604ec8b341a78006025404d81a5005636bc1c48de101a206f46d181911bca131c0ce41a5890a064401580d1000618dc2e4905f034a191c1d3935103e649ea0d2d05f012a02641c48dcf034e490480781a4834f026404a905f037a367c6ea8f411ba213340ce41a59f5200dc09691b3086106460018097012a02640c8820307650646068848b0a8500ae0688003032229740d381a50a8e00aa0d2c097012a02640d291a88057000c04b8095013246a400181bf0196003c04a809900560d146ea8dcd061a36dc7d78d9e805700ac0c881ab04ea0b0c92041ab8352000c0c886371e5a06ac793949f00c202420d5c093035212740d3851d08920ba485041a78bba024c427923a8323000c0688191102a17145f641918006025404d809904e6374a068c62106ba18dc06881518d2e0c5a068c51700060d740f18191279603a428b85df0356000c04981a7288603442e4835d0556402c0f340d1a88610bc2ef851706ba18dc0f3815112b60b7c1388f4301a20aaa0d3c35d0006069c2ef901b0a2e024c04d8095013214246e98de11bca09c4951819d0526085c3bb4293813602542638da2833b232c48583631179064604980030a2e06741ae8191042f05440f3419d8bbe06ac0d3835d033a085c01d82df04e20b0c2148064842f06ac0ce81a700724eb47bc41918356145c001835d03ce402c2ef82ad042a0b9a068c6491f35000e1ae863701a21a5c18b8003017e064404b809904de085c47088bf1c8a22a210bc0970136199410b916884df025c04c88dd1172391445242178c621ec410b93a71145085e3d987530f6218c42e193a7116d064600180970136230448888ab0b861d443d8916911ed04462e188b081a722cc2e1889e81a302fc13d80cb01a2034c06a8097013602640c88217000609bc46888e3121a28f42e9919502221d44300917684df025c04d809501320cfc3c39187076a231a10bc91f042e23aa001c00325e5064600180bf0a2e06441d580bf012e026431082c5075e0ef47428e8f052a0a4c163948104dd0ef604b8099092223ac45b91950ea6204c2c788de875f02fc1d7849111d60d8c45b43af812e026c04c8e910b923a121d5d07712ea51a2162c0970132231c45985d31302227a0c8c003017202fc31b88e30ba6188428b891f0322198c4688093012e026451e91950ea6204ca1e8879085e15b44128097013209c464c866a83232344049809701363274288850f096e12d428f82c523aa28f2001c3ab0cde1a5c0c88003034e06ac05980b9033a173413884f312b5000e0c883ab0d2e074405f827b037e025c04d809501320ebc0de8003067e1e1c8c388c711d60ed645b88e11f26465219fc09701321d2419f88cd122a465445f433f8e923e4404b809b0132463427a833f1189000e065800301a2034c06a809701362344471891f121a28f42e981110c6632cc64993b918e10ebe0c883ab0d2e02e40d4836f833a0c7a10bc0970136025448a890b230e1ebc80f419183220eac34b917d017218dc10b850912b6192c7b14217875e0eac34b819103a202cc05c80bf0136025499683b5042e23ac4918325a30e18c41924217812e085c46988c1122224141b19404842f06f47a0829520ee19bc31b821710f219242b68e4925420dbc2d8840e86df35744b84217847e190404b809906de085c29288c7202622da1dac0b3012606949d6954b2159085e04d80950ad240441e588ed042e23c21d7c3ab0d2e06448be80b3017202fc13d86370196034406980d50126025c46888e3123e049448b8631075e24340888a3d034a4eb443c821712010ebe4688097013206b4284895b147a3d8c31c898883230eac34b866f0126064415ec0b3017202fc31081a5035209cc92f93ad05a62e920c8c09307561a5c8be866f03a202cc05c80bf06ba058c15e869720ee19bc01b819f085e0edc7d481bd075e0a4c20786570322090c20843afa01e4dc215ec3af26e20af44ad905908610af605980bf057a069c21684291e850ebe0eb80b906ba18dc13885cb00763c843aa43ab83ae18dc0ae439d818e1a020e9d4df03a50dbe48288bd11be23b41e589ba83a70dcc06383ab06de508428d869d288e0d5c1d784990ac20ed40e98203077a) (q (ReplayFast.packedGroup 6 0x170c41a80938d2e07aa03ac0970136024c37b8f910e9201d4014802b1152170c5c688be8127024c0018373012e025441b80cb113d024e0018097012a024c05d81cb06da083441340bb9076205c269883c812743cc0074075a2d213d425988ec805300ac0018097013602540148915109223fc8b487b30e020442014c0750052024c0158a79121a025c04d809522d21ecc380917f145500a6049802b06e6025c04d80950052233405d91690f661c048bf889e81770dcc4644029801e024c015932d021a0354476800f021a035404b809b013218cc8b484b10f663e440a68701017648f4014410d801e177c34e802b012e0254478810d0a3223842e9919f11510436015800f0c6e460c45f88a902920cd206ac097013612cc04a924b041a031e87980048053177c0078097012a00a4063917f1145031e2ef800f0052237205dc3551179024e0018075108200ac001883f01761ec404940bb812e026c27b883c8127000c00790f3102e0dcc41b87510e8a1d8c04982f1215a0504419835f047e4fdc1c840758056003c0018373012e026c04c854d00ea20dc424883f231a148c3d987650ea6024c178827322e64bf41af82011f32205a03ac3730056025c04d809500ea245446b8211249612cc485407580560dcc03a916d0dee1bfc3b1833f042208a203ac02b06e6025c04d8095113e23348c687b30e02032a015c02b018e01d448f88ff099e242a03ac0bb005623141aa8075001d031e05d886f018e2e3451e40c781760434063800f0d2e18dc1aa9183276613f49b240bb8056000c05d884910de210441d8003099e20f205dc0bb012e025406a886f1456067453c40d58056025c04a88ff01aa1d4437f8111a2fe22c206ac02b022102ee05d916d0dee1d242e188a5099e229a05dc00306e6025c04a80d5106d00ae00183730176054441b802b100a22cc00988ca805705441b980bb0cc6231c8c885d30f1600aa0ced1790b85054604b8099017605448b686f70e92465437e878b0e02198c04d8095230e066c47288051181066e31892b882a302ec3318003013602540a8880510720c944214151800602ec41a8093107a1d4c5e2410d917a133c45c40bb8bbe003c31b800306e6025c04a80bb106e234434e8513230622cc06ac89f0b861d4437f80cba2fe232205dc5df0cc6003c05d8355100a032c47189170bae18c404d80950ffe1e2c22283cb14f1032e2899346817721540018097012a02648ca87510dfe02ec065884122fe29e2065c003105e025c04c91950ea21bfc1b1800f012a1abc8bf90f3104d02ee04b8099232a1d4c409943d10f2003c43894211141024e0018373012e026441a9195106d01d628980c7268d00ae1f0889e801f00ac1b988d50006211404a8099001e22642ea81a10e5e077c37f916d123621bc49288fb0cc6469a007c075001e1744490400f8056026c04a800f0dfa1bdc380878b0e9219ac1a0866311862494402886f11d2461c48d400f8006211404b8095001d01d631a88ac8057244c47d8003108a025c04a8367012e026c37b8f91068d003e1b388fa800721fc1b981d300ea00ac31b864b05e2003c0498003078a066a001c00f0056032c1a2885b0006026c04a80bb1bc236fc04d809502a102ee007802b01960d1406380bb04ea01d442d800306ae18dc04d81d70d021a5c086932d033a0cc406a419d9e023a9c1c68ef481ab46b406a887109ba219206ac099103e027c0d38959050d032e05d800f00560bc406580d5012e026ca54819d1bf636bc744833106160c34818909f1cfa391c73b94291ac50676049863700560bc432583c500ea003c0cdc5cb2469024e06380bb0056003c13a82f10c9601d400183570c6e024c04b809b004200dc0d485e727660df40cd83310b923a220cdc5410352024c04b809b279219c428e819b24f603f46fd8daf1d2604543958d6302fa39ca0cdc1a9004203a492e81dc8323192c19892de8177000c05d4151871a0b846ec40bb827e0642007c02b05e201d40018357037e032c007809501320d3ca38935f069202ec186815103364b046cf8db720863ebc6ea41518006093c015835705e20d24001807501760c341988095013205446cf8dc3012a004404c8db702e2027a0a8c331213e092a05dc2f106ae51c432586370136025404c8ee91b9a0f148218eed033a02ec5058150833b026404d8ee9012a37340d2815183aa21c2068c14714f101d601583570c6e0544015800303ee216c31b864b00ea03441af8331109a2144438881b10c2221431a82130bb64da20c8c09501322134428828b10e9034617883570126025c04d8517035a3a241a782770b962474952402b832203440158003012e026442a819d066222148ca83630e961d744388f991035067604b809b01323a24774934f1e020d8c0d540d18056034428f8003032206740de41918006222c4598097013206420cec871033a07cc40588550b1e21aa0f9c09501321ca40d0419d80562212068c02b000603440158003035602642e4819d1d3a07cc4598213104208061988eec83e7000c015819d013206f404b81f30c86404c0c841f3919600ac001819d037a0d8c0f941bd812e026444588891136404c3218890833b00ac001819d037a080444a852511210806001802b033a06f41008a3d0a4a22f2100c02b00060344001802b033a) (ReplayFast.packedGroup 6 0x2c1ca4a8b08840321bca01814f0fd62e340aa82390401090e06b823f0e7e3ff426c423981ae08fc47382288403055406b823f029e1fac39f83c90402128411c813f06062c0211cc15507920804250896d01d22ba4a2f420190de055416980d70ca22eb4128929900aa178c2da820082ab0f741e4849f02a908a631787c501124852111c51b02b9085e5da8b8484035604a6841f79cd253e20f9c62f03ed078e0f189c303cd04e62458694816b4c44071406f80de0d6c09c869b282e0de49158201246e4ed4017940b03e64a6c05a8b0a840301bc4398bd2816b14741ad904d22163e3405a90170b1901be43e8201032a0de409c90b1042e0cb40378222842f21f4100819517a508060a787eb005e04e434180cb0cca035c11f873f0c5e1f145868ffd167907de802814e83e70b0ca7f413990de194409c806f0a6104e6585922b0a7e21bc43385e902720f1c02c814f280618245f941eb955a3ff455c40eb81d628aa0efc7eb029d048e2e895671e9e2d7a06fc1ef056a048c38480de83af053c3f594030c5e1f14a6684e2829f053c4c981df029e18fc0eb863d0bc62c8a0efc5d12806053c31f86070c0618140ef82ff2a864e1a0efc7470335075ea019003029e18fc54641d5979e4fd20b2c9af169102260b286030c1a3ca2001c0030111074e001960e8397000c82941bd800649d206fc00301bd06ae00186ce834f000c7f441a589161a4c194418d9aa6063400240f181e228720d0cf9d0b6906765c38b6d16e905a62ec8d4882a71a0c06541419f3a2932088cbef17b2134c00240d397aa27d40a491da81972a5c06980cb0222050436a932082a316b4ab3414d81ce03a48da41418cce2e3451d411197aa13445f5410d94d20f2c53b40cb952e032c54a40d3952e28a40658a95152217449ce91ce819728a406980ca81c3301ca108c0281a703843238a77028e1374547942129922a4c2d28a910e8617449ce8b8d1476199c17680d281c33d2c06ac3310009034e414947514d20e9c4d040cb9716220c8798a5b099e2e7a05dd3dd1425026e2ea821127e5026617d8c6a812f44cc0ab408f854e1b02029c053213e0d6427d808f22920ab2029d127000a427c04c809705ba41f44848fc700a646c404d80bb028e032c8d980168177385471585771546038c27084df093629e204dc3590cb6001404d83a30176385471580111c5a15dc21e8a6d21021aa47178a98817700140a380bb0197038c53f40bb8bc2367400b409b8d421c8404880d7134e2a740a1820f1c0d025e04c865b012e427c1ac83a90742452415692d704861a6c10580550aca51fc7ae83f1261d0266002909f06b209ec1c58eab1bbe040c04d80e101ca03a416e82c107523bec15682a90d361a84105800100d60acc2e482d91e1a1ccc9e5859b1e1d025e00280971d56026416e809b9f8e014c0bf8e3081330d641d4914904861a6c6094097a24e546a04ad1ab1461024e23e94d280eb30840bd8c5a809706e40db802105c500aea3a8abb0de900a609f804a801f18cc33540038006003c3f580d4801f00ac007800300ea2e340a98029029d01d6007874b0006053c31f88a70b8622f2015c8650f121ca404c80cb022100a631f890a801f1d2c08680990052237406988b9100a00a408680990fe61d9447888a50f561cfc04b809b001e08fc17e861309e900a608680990fe61d943d5873f0df2025c04d809522d201d411f8141005200ac8bf8303212220fa014c23f100a024c402842b0e961cfc3e3800305fa00a405d8611227e500c57d41418136025c3d591690e961be404a88e11146170c8bf88b70c4220e203ac09b012e1eac8b4874b000601d406b88e10c4222dc2e188a280eb0504007c00f0a6601d20a0c00f071610ac4028093005202fc7dd835d0522085488e4093812622aa04cc86502821ca404a8099029a401c428414d911a221c04d80970f5645a4449874b0df202542e1917f111207dc41841418e520446007809501320502086c729001e025404c810d022205060d088968223026c04b87ab11ee45a4219874b028208fc08841418006035c488862101750446455800328061cfc17e860d02d104363c480cb0866000ca01810d114a23fc30a826f171a223a086c003280652ea007c003001e03560a780030c7a21e431d863f0bc6242a069c5c31149032e04d80950bae465a014c74b0df2025c04a85c3005102ee45585c3118101d63d5874b012e026c01580bb0b8601d205dc7ab0e9622e42e1802a80eb45a445f402b812e026c0154029a2fe20d2007c00f0fd600a43a5802f00ea024e901889c80eb170c42a40298fd61d2c45585c3005e2302007c89f0052222c2ea80950132003c3f58729265d00a60148003171a42b402b88d68053003c3f5874b01a5003e00194030ca618fc465400380060dcc46483730006003c41184d31195003e1b98003001e43cc46888c9099e232a001c02900062132015c8a922d22292001c003001e025404c82d703421cbc0ef86ff0ec245b41ca820d10e243cc40d4003800620ba014c0750056000c1b980970136025401488a9113e20cc51588a5096208449254029817601d4007802900560dcc04980d50292032c19a88be81ab23c453c88c9065e1ea48b640cb812e026c04a836a817700a403a800f0056000c04b809b107e20ec8b487b30ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc40b782df1faa0744612405380a63454045c063001219e433a824f175a09441ef845505bd014e11f80090c6e093c67e8c2f008a014c69485bb0b6a10042c18d19073e00048a893090d6a11cc7e48d1b1fa61724676407785664b248a84053983a002467e827b0c6e454c8d886b70be61b0ca018aa314fe0f2c37a8a710fba269c05f8c4a801300240b1404d808a010c66340318c6e4b4a004c009003e0284018809d243e4822004c053009a00242c981a0809b013402981a10011013602980090cee185c30e86790cda01dc1d1804d023610142069345034a0c9c68c8d250fa6131404c404d80ee160c029804d01ca03a407f81df000230bc12e8cc2809b013403b867900a619b41d1867503260814214407780a60cb4026405997e62fe2029c2c305ce52cc054404d8cee19e4026825b009a18dc0298333000a016403b83010c6e2f0c53f8147241e00bc520405980b218dc0298333000a038c03bc66d0c6e3fbc355405380a6001202cc6770cf255aca3e405380b2014a026c00900ee055c2d282d10c6e022c4988079126601348eb408b8cee19b431b8c2112be4dea03bc00500ee18dc29886770cda055c2b386770cda15845b98207027901666178cad0cee19e4336867502ee05f40ff82970256025a029ccad0cee19e43368675185e05dc0be8fed052d002602980590116014c0049403197602d431b8333073234c433b86790cda19d4188816d1fda33a40109311174e0aec7c18cd1187e04243ef408b80a6002416886770cf219b433a80592806053c3f886b10116055c5d3933d125d022ea018cbb0cee19e4045913303fe02d664b81710009022ea018cbb201e02d498881a302d64f0c6688c9702e2027a02cd4031a51014e004808b03aa403c00280590cf219b4885811100a60e8c10281768223001480786770cf20e64088819904d2078c640817b184d078e00281e30306308a0f1c1790009066631b8a7f000a46c40a38c5f02f2316a088c63714fe00148d881470cee185c33c861b062207fc103816b274a44cc2868a4102ae08a462e81990221075631b80050cee19e43368675197634a40b88c9703fe05ac899815712622e9a045c00900b2022c0ea80fd0c6e001433b866d16f21aaa0eac637057e0b6c19981ea8117002488580598c6e19dc336859e8013002402c808a822f168ca8d408ba0f619dc045847f268a02a631b93fe811741ec054808b2806090c83d408b8012016608d811f082d00260b786370cea0b0c126900f20b21fbcaf780fd022e002403c800b033e09ec02c808b2532500c62c8d45040210f469b408b8c6e002c13d84332806080202cc079022e18dc00594b32796403c30c861b0116035c820805903ad022e33a8679055609c440a867703c607544ad400985860934807905901fa52ccaf787ef02de045c0f9826d29b208fc9888e610bc656749e58009197630fc62c8d4519f633a46a38067214e0adc00186b4801300243318238801318dc8d88009201e186433a82d10cee19e4336862d0c3629541378a4101160d7c799838f17861d74820873f254e36c4181426f8c6e3ff48db87470336305a136c637001219e433a85c9055507ce33b86370cea07cc2328bc2849b093431b82432a361794054c6790cda0cb405482dd05f20e8a126d40304870cb469442398c6e46ba114c637134d080661f920d18b107ce33b867508ca18dc004827b03e646c453f8201045230e469e8c570876030440142298c6e124454e42018c6e29c20f9cc3f1a8a34fc8ad8c5883bf485c94d824e82ef077c64541718cee19e4336867502ee05c461f90c7174d02a631b824f015107ae30b861d207905ce31b817283bf30bc0bb8cac836f18dca8d4165aa3a318a0aac3632105049e2ec9154817350f48d18812816702cc05c90ad05e251448c78e6d03521cb2091c3631629041634c93652816193409340eb820a0a1416c407982ca29ec03c8123169e053c3f5873f00f205940aa80eb2926136c4fd416582aa03ac03c814f0fd61cfc091816514f228f4a4989a282cb053c3f5920309b628dc091c06f0ca2048a0aac07922c9053617b92fe81d701bc32880eb02472e3400540eb829a053c3f886b10fd6500c075815502ca2bd40918b4882cb1cfc33389cd162e42447ff4155829e1faca01862f02ca199c3e289cd0baa2b52075c0eb00f22c7a075c14d029e1fac3a5873f00f203ac11f815509b62b9451e8029036105560a787eb25522d3a075c14f0fd61cfc075414d829a01e45a78667029e1fac31787c509b604920a6c079029e1fc435887eb0e7e500c53c814d0cca199c3068b4511762bd459c82fd23e608fc168816506ba42cc13686d6829b053c3f5862f0f8a174c2e88bae81d7136c07540858ba207ca03cc079010a0d749058b8d281621bc0a683c8810b01bc183407980f201640a7886f0fd618bc34187c50cca032a03cc08501ae055403c886f01ae08fca01814f0fd62ab41144079a81621bc03c408581ae055443781df281601e6178864d049a3eac03c81b70972171c04293b283bf05540ef80d7047e18bc39f82fd03d618343e241558d3221bc328864d2806053ca0587eb0e7e2e340aa80d7047e08e41e480e90402039c34a85e30a3e09bc17e8ffd04860bac4318b952966021c9f285b5082d09be06b823f0f5608a42e989bd15e6) (ReplayFast.packedGroup 6 0x6c2d286190c2e18dc08b401b88fe014c0b1801b002a022c0b3812b080e01340af81770d6a1dcc7e481710012013c6828cd51a020eb409e404faac6013c66f94f320ca338c0b68ce682bf00540b1801b00a6022c0b3812b080e01340b580a1061605dc35a87731a323454832815f1a4905ae0b586b502ef1e9c0049151195505ae00486790cea0a9416584070ee605c40b58cf119e64194a798cf919ea08240518b95034905c66648cc729e641946658ccf02db028c0af416b8ee600240b58d051a024c0c265831b191105ae31b810b056209f403e86bd0e760b641c5800a825700246888cd10216010c09541678116014c0b1801b002a002420083fb1a223344026810b025701f435a86b70dc63f24361956319d204ac1658cd10012344433c86750466059c08c8cbb055a31648dd88090386328a0b3c0a106a642a41cd8d47192e09549448ca28117160c00d86770152432c871928e80a718dc61f92ed02c630fc2008c35080e30cc00a8c29001230b400d805318560b3cab2930329e64194ac28c37187a12841048fdc80a7006c1858c2e809f0024682956319c1006e0298583002a00240b1801b197e30a46688407009a164c03b8cbc8037006c0b18c3f080e30cc029804f186a00246168583091a19e433685931856558c38d877d20ca53cc9818c3d186e132c26495850146308c24d84a1040e277c1d28c270bda12b44d8819c8037013c00486790cda18dc021801b1a0a34bc085807d0d7a1cec1d2808b1961006e0b18167080e006c69841678086014c02781630b06002420a81671a02042c03e86b51f92558c2c98cde82cf0eb40b380430b0600240b586b50ee63f2409e859319a905ae00487a71955059e1d680430b061234085807d0d6a1dcc7e4906529e60fa426584c92b0a126c25089df095a04f42c980090cf219b466e8ce319ce321405182070bda0e94653838d14ad04f6110926c809f00540278637080216ea027cc3f02c60fecaac80a919a2010c0048d11021601f435e873b0d761e943848d310cee19e433686750a9a126c0278ba7097e060427480d7037e44e465d404f827e010c0048d111a6219e433683a5009e32ea095c36919f503ae5db925a812f00240858101189101d605080a30b99014e00480751a2230fc00a810b1a62014c02686790cda18dc65d83a500fa1af439d808ba12a09ec00540758c6e16d2027c183021618dc15a81ef071a44e410e8a4901d606fc2a684db009e27fc17784bb0aea37ba027cd2d189a44e484a81bf04f64c02026c04d1866013c61440538c6e151402984070b65014e00a8cd11a6234ec00dcc3f0086002468882b50cee19e43368675197607bc00d84731a7e55741db844918b2494c0b38ba6803730fc0048d110216072a00ac08b027a04ac1af8015012e01d402986372a36160c30b861d28060cac53f801b097e30ca09ec015027e01d433b86790c6e0a348d8940314fe05240f382288257005404b807500a618dc095813d2a36160c00d413d861a30c2095c015027e063c04b401580ea18dca8d809702de01d432d816300a6002433b866d0c6e04ac2d0813d030e00546168c891956335408492bd19fe057c2b0816d1a1d005604b805302c601d409585a1027a061c32d86770cda18dc00a8c23184e05ac0af8561187a05b602c8551098e16b45fa416b8c2e20b20afc6770cda0b3c10494150349005604b805302c601d409585a1027a061c2c1816f0cb608fc08590cf0d6a1af47e4873b049e057c5ff810b001219e433a82a919a6321c65481191a864af40f6801519de07e484084c719f1057e13d865b001219dc33c866d0c6e19d413182b11fa60aa416c8c1b194e04641c685f319ba42042b08e9904fd04f62c180091842319c6368c65008a01da095c5a5082902d62c1951a812f001404b823d184205fc6134097847a00140c1818118bd01d60b18053001219dc33c866d0cea01d42009559187e34440228097174e454435a86e3016a402c095812d192e3f5c65140b5801234440c38c972a5a33a43f28cba812f025c0b180750802014c05a8bad216d02d62009559097e04fc61f80450b06063c00480b51a21025e0b18075080230fc0c0800480eb058c04b807508290266a1d824e80eb058c02980090c3a19e43368637242e4c442da8583013204f4199900b00ea0a641d28a4306ea0ddc0d2941320b901d60af89872b2a01d48928c7a827b057c0c79311049e485c00486770c2e187433c866d0cea54b48b092f905be08b4920847f023212a42b08111a1020caa04cc63700a616d42c1824f04f64c4490b80090cee19e43368675022208f4a96916125f202640b78c8505be08b49208c89190211fc5d08119095215841c690811919044631b80530b6a160c0888c6d18b601140048c67062201dc63241118c6e014c00486790cda0444199813d061a0e9209ecc8f097e06044a041118c6e014c2da8583031e006e02080090622006c66f80771a01006e1888041049e09ec00484bf016a32ac66a801b0d6a1adc7e486c31fa6455c6759031189102d61968311061a01dc5248cdd071a329a04bc053001218dc6168c35186630fc1d693110b6a160c04b8c230132308425f82fb098a30f481b832d061a309c4d58a488133061c11e4097a622093c00486790cea132c17d83e918421de411e916125f2)) (q (ReplayFast.packedGroup 6 0x1d4020804d027e058c01f8015010e062424586170c3a19b4840832b04160b3407e82032a4a035c7f79586809b058ca01803f00ce0134020851f00f2005433b86790cda19d45d38f19081a159c4f640678082122c01f80150cee185c30e8679062a014c0c4818b010e07849df832b04060b3407e4053802a19dc33c825a808301045ef404d802a062c0ab40418cee19b42b0403f8152006c00a86190c2e18dc01f840d080634a408b8015007e103469484091a2a082c0298cc2807f18dc1b840318912435200dc6770cda159a00ac01b002a00240188583009a00fc6168ceb19aa16047e98fc90d6a0024897807d010232fc01e804102de4c440ac8c66807f013401885830036005400486790cea00fc127931104f650ec011821f00e616040338ce50566350c38a8fc90e6e1ad416c838b00ed019e00485810cea19e4127943b043e008c13d93110b0619dc33685f700ce0e2c045807d010201040b7815918ca2e9c2fc859118dd022e35a86bd1f921cec6a182d90562334a033c6370bee19d40048679049e50ec10f802305522eb4988858300ee1ad47e48d430002563c033407780fa0204020816f02b2562a039c04d0cea002433c803f049e50ec10f82a90062160c00d8015187230ac2fb8d43187e1c6c2c8877d00e5019e674858300ce337caa986b50ee6217c2c88ce080cf2714aae929919c2338c05f905702b61df463286bf28ad01360269031002a08b41288063007a093c13d8031003618dc03380771872307c61985f7226e30fc7bf8591186901de2c1808b00ee3392045c5830bee022c69b8cdf0bf21644699408b8b060a0435a86b70ee61b0c42f913718b2164462740678012342c6168c491a0204bc140404d801200fc65f801b19aa30b400a85810062160c12e403f803600c42c18015001219e433a804d00ce30e461585f72ac630fc38d803f0b221df41568073986a53cc42f959e80cf00c400d804d0b06005400486790cea16040338ce50bee33a401f8591055a338489786b50ee6415c42f8ce32aba337a033c031009a010c2c180732ac501362c1801b002a30a465e8ccd0bf217dc664859119a100fe0188583007e006c00a8009009a30b465f8cd50b020972026c5a50b0601346148cbd0bf21644664404d822618dca8e807901561ff478c82b508e207f40de8c2b0086074a01fc01b002a002461c8ce51a1633342c083192ac500c600d8015001218dc2da951b187e34446a28ce9007e172469f8031049e40c413d8c59211a408c6e0403f8c6e546c2da80091a220acc2c086770cf219b433a8cfb044a00fc86095ed008205bc11e8ba6807f0024688803182c2334200dc0090cf218dc33a8257003616d4a8d9205006200fc66882a52a3a28641a58a16807f002433c867504560262018c27b049e00246888cd104fa33ea00dc01b007e006c2d08031002a18dc005824f0b06164c6a28d3b02e6334423780e3008610cc8e984d524d500c600d8031007f164c61f4031803600c42c98d3a806300c400d8583002a002433c86750b2635140b18413053a0ab4668955d0086454469f907520ad00c600d80090b26344200dc01502c616947b44015802a006c01f803101160132018c01b007e00540048031197e3404029c577009b18dcac14031803600c401f8015009a18dc085807d0d6a3f24029951b0b064ffc24d9403154629fc53883cb198e558c66f4053806200fca298052809f12fc907403f80620fec004808f01d600fc09e8109195500fe33c8015007e006c2d2803107f655140df81190256422c075808f009e0b3432d80670086454405a86bb0e12025c0498d39297232c2049c47d012629cc2544097837e0464a25816f19621c94a5c8d2f06a634e2033c10b037e046403383fb059a196c6648473016a0104631944b02de329486780df0d76331438483532972333a01fc12b01d6023c00a801b00620fec04b813d01ba3324623803f0169037633a80090cf20ab484586370086454435b86c3016a313c1428809037e563406b80dd18dd02d631b80b51ff504f600a801b001218dc6828cbf008602d48ae412b81d6023c00a801b00620fec02782cd0cb6169400486370866126c22a942f012e07a40958d05197e010c8ae80598b4e0162095c097025633246238473007e072c7fd88d9056a160c2628cc521c6333a095c04322a21ad435b87670d86496c627847307621082075c08f002a00240958433089211546658d0901d63142095c08f002a006c01883fb009e0b3432d85a5001204ac08c95452aba06fc6658d090086454435d870908fe12a407e854d03d240a465a412b811e0054095801501ae19d40048679055a18dc09e951d188d04f600a80d70c6e2efa095c097001206fc0958ccb1a1231448979023101104ae33b8679076e494c0f3408f802a00c41fd804f059a19dc33c808f186e0edcaae844924a6079c095408f811e006c0048c2d00620fec23f865b0b4a19dc336813d0232551485284a901fa06fc13d854d184e158498c8209186104f6047803107f630d400a8c29001230b400d8637183e04ac0df88090d8a3f9c05a94f2825730a40048c2d183e0a1433a8679055a422c31b958d01ae0374610408f80620fec61a83b108e600546148009185a10cc22a8c1f011e496a018c0310035022e61485771865014e0db801a809f) (q (ReplayFast.packedGroup 6 0x9e2075c11f0242046c031825110de191c075412f8d3a4f1c1ef41218822058a08fc11b10de191c02a80eb04a1046e090812f023e046c072869d1e962e6c9e38163043204d4ac084112116494c1988f23049504d601b8f511e460532097c12105863e741734121825e0a8c0958121251e14ec2794121825e04ac34e926f024212847954121824204be097940b0cf619fc152864702823c8c09a81370b8e01a20a0c12f0a32146c8a28141029b063c1254141a1e6055a07ec2c901f904f65448a8714ce20a453a412f93d21a742b38119079104ae33d94e8824f082443781b90702450a014cffd1ffe08fc014410590de004a004c0090209045e004822282230024172410d801249ea084c00902b903ce0048a4481d7002460540e1801235f206fc00901e503760048b3481a700241e240cb801242aa062c0091bd502ee0048f8a8173002496d40b580123cb2059c009072d02be004909a815700242b540a9801208ea04dc0091e5d026600490f8812f00248244093801240fa047c0091eed022e0048fa4810f00241e04081801215ba03bc009077501ce0048f6280d3002431540539bf24204856404d8a2a004a00dc0092865004e00981410035004e514804d00364fbc00d804d1522054c54b80130cc6174403482d105ae352411f8a7714263eec0b18a690eb216c402940699522054c54b8663139a17442fd404d9522001402680cb0cc6049c53b405981662052026c04d151e29dc2678a82809b0134509405390522a4a026c00900361a741118012807f0d8c034401b9522006c005803f047e2a5400d801308d201e454b8a950cc6053c3f58a29177629a201fca2902a22a5200dc03f1521004e00d8a95009a43cc009404d80a6001200dc0590036053c03c8a9700ee14d43f687eb0cc618bc0eb85d1009a01cc95d8b5480ef006c0a78079152e01dc4d9807306be0d8c85689ca80ef500c03c8a970cc61b54a5a401b803629242688b7680e71fa478b868680b32ca403c85d103ad014e02984df14ed014e00d807716fa01cc00d807715fa050c02c8ac502c6004c029942116fe09143a1407780ee1744039820d00b2004c029801b0c9653249ce80bb0b4a0e543ae87c70e7e15ec9c78a2880ef01cc106805900a6004c43485a512de2b82039c05900a626cc0b18013284227dc00d89d313821f644fa405982c6004c02994210196006c02c89f513a627dc2e886310c8201cc4e58363100d01ce02980590026058c065942113ee27d42d3869d0cc601044ed882913c1016600d801302c65084065805915fa2cac106864120e650941af8af706aa192c80e81b5015d016600d801302c61a74065854d00e6038402c8b7d0172174c5aa80411779016603981430c6a032c3318059041a22040338b5480e71744004801302861a7453b8563241e04340628a3a80a7032c331801b1fc227e45c08b2d041a050c4408b571812014c2e88067841a420c35281c880a7302459689f90196198c5718b0317b1004e547801b002629242678b7680272a3c029806713822bdc58e80130195019e0298a8f1342019c065821116aa49f45f54067842218d42e8815301962d640aa8a3a80a726840048153152e198c00d82f100a6019c4678ac5215a0d7c1be918f254e3c545be8021006e27346be880b23ce2dfa033c15300a601cc56f90ad001201cc60185d102a6014c56f890f00ce18d454b82f106be0df48c792a71e2a008401b8d7d180a01d6320880680e7054c0298a13001237e41aa8211152e198c17890ad231e09cc2ef835f06fa0e4c88490731e2a066c01080371afa301a033c15300a62a5c331801b05e228ac5588afd04e6177c59483930335014e54b86630036014c5158afd013618cc58940538036198c31a805316fa198c04d8c0280b3006c5be40538036041c526404d939a365457040418012031200dc02f0082006c59440419f3a00fe54a814f0fd601bc4f88a9680373e7454a940316aa0bb406940158ae600d413b82f7029a0c4c9ad4009807e005433a8679009a093c02a8251045a371c0c5800905be3fdc0298163003610144c3840d0cda19dc2b080410c6e32dc64a8bf48037006c0298015007e19d433c804d049e0154128822d1b8e062c00482df1fee19dc3368ba7192e32446a3401b802a01340b1861700a619b433b85610416010430c86370b4a006c20185a300b22a9a029c015007e19d433c804d049e0154128800905be3fdc08a92170416185c30e8110809b014c0b18041002a18dc0268067080a0ffc3e78d3680cf014c09f8041007e18dc03389310a62005431b909f29060cca033c05305f60104423813f02c600fc00a80090cee19e433686370cea062404395a12a3a561415682a50ace126c2b082c901264512026c0730b4a014c0b18041007e005430c8617009a10240db85a306220bec09f95a100ce34cc2658c8e809b01cc2d28163081e005433b866d009901ce02981630082005420183ff00e600240338cbf0bee3332039c0091a0217dc69a40678c6e12fc2bb8be280a7058c00a8053081a006e00d80a880a7005433b867900a609a433a80090cf2019c15680410c6e0592033c053213e0052029c041007e005433b86790cda18dc33a818b18c62e9c551857718da0136a7380a8808301e4020851f009a500c78c806700a624ca033c6190cea) (ReplayFast.packedGroup 6 0x4ffa05fc3cb03c902d616b91b8805b121401640b380360276017800a806300b48814027813a51ea00dcb8d06ae02cc00d851b004e4bcc0cc81a9215a01e41a185df006202d41bd94870e5a0194327805901a606e205ac5df004e0af440a40b38166040c0cc835704e63044084834d014606b41a886a281674bcc0a89583016602d405d86630c624ea205ac1970176463420d85df005e00c2059c197017602cc178852302b647743d888110262193c2b68056816709cc2ef80bf0a3a02d492086a30166063a05dc135025e133c09b408da9f606dc07289c7011a002a023c0471f3a025604a8158808f04fc1ad86a1008e0e94a0394831b26146c1ad81e101760a7c028800528ce2dca023d4831b260464350851b16f2011a0ddc5a510d2546a0b2c165026a148409b41b989d612e20dbc4eb0375004e2878012836b144400941b38856004a0d6c42d002506962818012834710bc00941a18a7e004a0cec4f90025066e0d98012833306b400941038a2e004a07ec1032109028605080fc832b001c99b41938c623a8a0c7d57915a10626957815282371744ac1403f807e046a0b5ca2b147a12f45a1411f98320d7c178834f0cd63ccc0cb8701023e05ac0e64115822a0902006c00d2aa1061e0068adc812b003404a417d801a0ae2056c00d015905ee0068aa6826300340984177801a2d2a0b9c00d17b905c60068bc282df00345b0416d801a49120b5c00d12f9059e006938a82cb00349cf4161801a2f420afc00d16a505760068bf482b700345d84159801a269a0aac00d15f1054e0068b1882a3003454e414f801a2aa20a6c00d15ad05060068aca826f00346004135801a3052097c00d17d1049e0068b3e82470034560411f801a275208dc00d139d04360068a4081ff003450140e7801a29c2071c00d1515035e0068ab6815f003451840ab801a2952047c00d13e502260068a7e810b00344f340298d4e1fe47c78749005102060a3920e80f30d149a7406185e201a202bc0691cda0c7c1e18355063e09cc055400d80ae00349f3405780c2003451689a500ae01e40178a3e80f3053c3f5873f001a01e202bc061001a2694516814f0fd61cfc02b8a3f00f3524c53d4057801a2a6403c85190ca2002c2f08355015e015c552407980c20034516940301ae08fc4ef808880c3053c3f5874b0e7e1fb400686510c5e018428d8a2d00f22944005835d010229b4a04801310de2a940918621147d02060a787f30eca1fac3a5873f001a00a405f8a3f21423e84856407980c21a8400d8099161501860068a9880b30204070400da80601645ed8059001a1744331814f270a1faa006c079001a021402c814f0fe61d943f5940301ce17445a080ff05e24e1403089730cd10036030808500b2053c3f5940300f2039c01785d1001a2d04331808f047e038c00d89c90dea2bca071c05901ce02140179403029e1fac0068b3a811f039c071400d805e01842ef87c709b60a2451e823f001a023a07fc07916f50216333808480b3016407380ff167217440a787eb25522c1207fc0791766018402bc0572159016607f810d05e201846fc85d100f2053c3f587ab0f8e500c2ef802f231e01643108197006208fc009841b0f1e15ea086c5d100f2053c3f5862f169a1f1207fc0e701ae08fca018669029e1fac31788f481e7431c84f82ac81cf01e40a787eb01ce08fc0798b33139903ce03085e101d709cc017800881cf053c3f594030cd2273204cc35b0a3a032a030c3070ba201840a787eb0c5e00bc9098a0680df142c009406180c20c1c0a794030fd636040378a3280c3198c9c4814e80970b541b04047a46e0be2018c1a904e60dbc18f80470ada4a1a004c355273221da003cf4b000e502c32380091e460c240108037013206541ef400980123d2c64d800706622feca05803110de191c34e800516e601847ac80f3293a0cac31382f505e60bc40ab924d0a36159c852952f017100267a58c9b000e0cc45fd8647061a0c1403b8163080e00145b98061025d001e0038c9b0012012c09081951cbd012e004849b02c5002634e80090a36159c43780130062326c2d28acf235a123410d400980622b3c64d85a510de004c33291ad244e43cc0038c9b0b4a3e74018886f002619940908f41001203242af8025023d00260ab80171c6a28349ec8a46800f001c87982831935001e64d8007081a058a003cf9d00620b840b1869d278e537433f851b0abe001c437803729aa039c01894890096055c00489610281012e34e93c729ba19fc28d855f000e21bc01b94d501ce00c4a448f4b2816062ca82814109e6049c02540e7806226540108035006252247a58f9d01d6191c34e816304320b8409a93e31fbe491c09b800901ce03fc054810d1d76371470b8eb11d662bfc364410da5de046c6e440079f3a00c42af85390a3e537428d869d278e52247a5940b01d621bc00986472a563c8c0038141095e265409a841b021a13bc17587ad1f1e0bf44cb4141a9ba146c0758031038a36ac40e8dad21e60a84917809e826b0b844ca814102363afc76481351ca905061708ebb1d8e394c09ac4cb2515046e4ca8c0f133503ae127803199363c74018811b242e03ac2f593f881d700c423f8f9d0c8e1a7497d85610cf619fc90c8f2b0942390a018c0eb0236326c5d68030802f005cac4411f8d3a)))) (q (q (ReplayFast.packedGroup 6 0x1fc002809500a6001c046c08d14e9025601f800900fe001402c804b13fa5324046c4dd1509012e025808d00a217444f2408d8096023453c85d10012146c34e85d502122b52025c009011a29e4025864b00121a74048851b1e4a18d43319207007e02442ff810926a90246028899c811f0144495408d80b20024198800509ae29d203fc00906620162025c04b00fe022626e84d71621021601f8a4a80ff002402c8331126d01c6726817502f2383a033c1830302383a025ca2b02c6002434e8219037646b40258a2c80c701444df405980ae118c2e880590b4a347c690922480b3002402c875900090186325800880bf002401f82f5006a192c1308327257e512202ecf4b0011016602c8d7b03063aa202ccea902f205fc7318fdf1c59015e80e800880a72a045468053099e2a7a029c009018e2a342698a8080a329d40288163001243cc53c83310e1a29ec53e8f4b0c162a02028ca7500a23a7c0024051800a058c0048a25000e0144a0e8a6480a300fc0a18a49041a18d42e9920f0df6073c0538a81146e283c3318066809f00fc1af8a49215a56a2025c5d10f99011e3208643151100fe7ce8008807703445154037809a06d2018c937013e3a62017c309049500ae0c580f280533f9c928400fa20e0372006c0f71f3d002e3ff86a70f7e1e6c1294009815e0024005802f0219002e00581590236199c17694750111002e004800b00621a6c04c400b8166002c004804727fd002e0b7811b02f90026055800b005202bc007811b0012177c0b7800d01fe05b401f400d815e046c014800902de022400681490c6a20043ce866b0e8e51d4a498613026a049a006c0af0c6a046c014800902de19ac3a38089029220043ce85df28ea4acc0068613078e058c42e849b02b500363a38009001e0034267803a805300a40078158805302bc044811b0292030437d920f078e00dc9c2875d2b06041c014802b021900a60918029030d00de0a480310bba199408281b3009a119c052917f2676065c51e8c11001500a601880370015003e0148031029e02ac02780b30cc600a4018811b183201440298123029a035c05682ed001e469c3c190831f2a1f145a187650ea61efc16a814b101651e40c290dd009603f439a85f7035d014e059810d01a602bc1ae805101560d8c27f40518052039a027c0ab0166013c08d866305ae1e0c1b1810c809f02cc0aa8153202a1d94331811b001d012e0a0804b20aa0ce2014c00b1832013c08d8029015d013e059810c8053199c01440418366119201dc15d02be023c0b081372342292a01bc0090d320102006c00d036100c6028854d00a614c40b88037241e01442a68171006e199c01d8217092230643e287c100ae147c2ab804f010a1fe43a487ff0d6200c40e0833b06be17f416894ce80af48ac018404f80a2133c071403b80a215342988873006301442a6821700620144248803700a60bb40b8854d0cce30643fc8f911f2a04fc027803b02c2407ca53819700b2258a027ca49007700c401d9582806301440188a49099e292a018c03700a60bb40b88667006202547ca403180a21244029803702e2199c2a68c190ff21d243ff86b10f16193402b8031009e04bc2238197014a0cec04885a880af00dc60c80510cce153402b81710922014c3fc87490ffe1ac4326803100b2065c19d868b0b5101660b880d3006e199c60c80510ffe1ac4326871903c20534339807080af05c40698051092200dc02982ed0cce30643ff878b00ae3e5409f8059032e004c20d8b9d230d016601b8667183205c402886a71f1e014c7fe823f0ff21d243ff86b10c9a0cec4c085a904c640cc2fe814d05a24dc202bc17101a60144248803700a615343338c190ff21d243538f8f0ffe1ac43268ffd047e015c0cb833b130216a413190330bfa0b449b8818680af199c009841b009e1102029c18900a305442f180af006e05ec082817105da199c071864509661f84ac14037806e0274086403b817e178c0bd4037971a0432019c1a3007500c609f827f016605dc08d920e803744b409c8264802b50ec11593708013006c178918f00122054018812d00be0052018c009214209cc1aa9399102a08fc85682f1231e4d7c2ef9583003600c41879059220601fc030856d2a3602bc988808d0366053c0b886631a9100c600490a104e60d549cc92f7015e06340048815047e4284178918f06aa09cc9af90ad0bbe560c00d8133063a53ec00a806301b6056c0b880570ada16d4a8d8d2b1a910026178918f04e60d549cc935f215a177c07695830036029400480af0062008402880bd00ba02c4a7d817128a2014c5619087035a1894168806f08fe54ac098811f01ea349c68b8caf1a423f4468e403180360024178918f04e60d549cc85df01da005409d813300b2071c032401585e2463c139835527324d7c2ef80ed0e5a0dbc032807f00b10026178918f04e60d549cc85df01da006c0048021006e066c00a80c301d200c200ac5df01da002401b82f1231e04ec01080e1033642b40cb835f06aa02dca28805308fe005428c816702ca13c43d88811006602ea00ac0df0abe1a8a004c27300360d540048015157a355a004c2f104e642b418785df00ae1cb402d800882b701340d9845e826b091cac1413181a629e400681730ac504be907804f027e2e7492140d38a36) (ReplayFast.packedGroup 6 0xc345fb800280870b0c07081dc802b0004014909f0cf619f46fa40138586031a001c00700fa000a007c15704f6005c007800500b60b5c63480150026014200ac24f132a384a009c5d5041a4e149f8400f800a01cc2698084801b0014000815706122dca001c01b015d000600080990006169424680f1177246b43e64003814a058c001800d07de5602006c061021d000e000805700b60164001800f001a3be400080f70026133c05b8d86801b015c02e800d01ad004e000824f00c2010c339805d00ae013425e82f115b23b0a007c001049e016c2a784bd1d82041c75b400381f600040308045008619c4337805d00b603c4023800305e2005407a848b06460d7c007809300d2019403c91ad002606e41dc845f159e201a007c2f100c2011407a832306be0c9c24580f901de169402186730ce219bc07886630c4a171c2b8806f069e065c09994fb001e3674a02813c802b015c088400380ba03f403080430cde011400080f5090a45d413580b8800303c4331801500c2015c0008043008a16940b180b3008e030c07c846b01be11fc244848b00b2017c06080030762033c3428d231df2202c40682b30f8e01ac26180e9014e0c8c17587d10b0e089c02483e681d339b492f8573023501ae08982b30762011c035808515120f942c387750ef63f9c3c08fb1034e42e42108423226a0d942be843727762fc2067c4c50831017e030804300ba058c05980c3090a11fc07480fb0cde19cc9108671008a005422f829108ca516420583d503ee473481d832700be04cc06741118836109406040c3818601840b180b3008619cc337801500ba432c4c591750221046e1578250821f010c337805d033e0fe2061c05d02c602cc0614015821e005406d80df20cd005608d8061008619cc33780148237018408d8044821f018402180450cde19cc087811b82164812087c2ab0552042c900410d842601ca052c0a50217019c0b140f180ba014a060c05d02c602cc001810b01e2030478585bf0b8a172403240f180ba058c059810d021e00346918f0b0b7e1724aa5805d00c20c8c02182f30ce650ec56780f701e21324359410f8166018407a804481af0ca406b8548821b030477c410b82c6000c262810b08320162085c0b300ba042a001c16301660174001805902174a7c92b40b380ce0292001cef302c6017408985f71e12019c07a8c1301820004783806b056611c42a78a6b0166042c7828439086a376c7818ea522c63d140f88003037e35e4381902882171724aa58ee71dfe07f46fe4107898a03da06bc20701ad03d602e920506420b34030823700ca19bc02140c1801a469202ac007147a285402a866727b102660308044811b18cc31a8062803b283c5128a3701ea175400e404d95ca05aa020c04d008101fe53682451419012e26e84d31509008e011804b00fe055c28d80c08097023402980590096041c04c8a84820f014c025805909ba0412046c059011a04160148004811b001c74f808c8203001c51b84dd147900fe10984dd00e5002601f8876800f001c00440ff8322002207ec03f1f4d03de01f928a80f300fc03c40f5807e4d52079c219001103c601f80f081db00fc08e4019807e006206cc0d900110336066800881cf257400440e3807e39d2070c03f211d037e01f905881bb0e9c00440db807e403a06bc2350011035601f846881a700fc9a140d1832a0022063c03f25ed030e01f92868183537400440bfa83a002205dd3e9001102de01f93de816700fc9e640b18aba0022057d351001102b601f911c814f00fc34640a59ea6002204ac657001101f634b800880f700fc5284073807e2922036c03f1441019e2d8800880b700fc1704055807e293a022c65f0011010e32e8008807b00fc504402986620022011c00902c602542d88043007a38ec011825129b20aba011c009007a38ec0338e290086058c04a80590caa00d401c8073045608b470f8e2100d6008c6aa8405081656f471c8e371c1e38f4832810f03e211dc0144023808608b4710822b1c3e00e4011803d1c76019c71480a504f6011471b83df0866114c00894cb0fba408c6dd403d80ce38a402180a504f6106c02a8d55175a00f40118231045608b470f8e21008a38dc88883de808b042c02280a700f900f602180551aaa019c714810b0836029413d8251238600f402d8e37002256943ee90bf0d890156021805504a2058c04a84051c7211cc0368fe500ce38a4021820b1c3e0acc03d406d80ce38a4021820b1c3e0acc02c8e0f021e058c04a84051c7201b40d581ed03de37b41868e3280f7087c052827b045a099c71040678012010c02c80671aaa0cc483e40678086029414d801129960404056806700f502b60048163012a010c2d892011c3e02941478e2104f6029e35a871d1c81010e021803f001238a402c82c325ee355403380d4808700240b180951c3216c40538d550216010c03e86b50e3a3f2489a8e1f240a46f471040a780120b440b18095014a38642d880590b4a31d463c80a71c3e02ae0048331226a427c1248010814f002490282a30662427a052c03f0012058c04a85b10b4a31d463c82e11c5239d41278e19120617449aa82d7001628645028d87141a4e8c003855d1662014a04ac09500a6027e64d8008813b21a400440958096025402c80998012134c06a40958012)) (q (ReplayFast.packedGroup 6 0x28ac2678a268007002400b801300060034005816300a600148d680671772005412294271432137432080110979005653d84dd017e12f2005c00d0006014c0098005235a005c004816300ce4b8c00b807f159e198c00485a5028e002c41480e324390036006816280232d6c058400b9542002c537400d8012008c033800300a6004c00291ad001a051c53e804f00e900360128017047e005400480230006014c0098005235a00442d28021001a045c00d40218cc602440108081001628d2012c017047e00540118013000a035404884d3010228e2010c02100f5008e00180530026001400b823f0ba2277c03d8a7b002a03540a38021947e39e44d240178006014c3318017001216940108a0f144a05a453d402180a6198c00b8633002600140118021159e1a24502801300a6198c0078df3003a0d5c17880b4804701b401e81470baa3a62010c009002e014c00980050042134c50840218c66198c2d2800f0baa0b5c28e80cd09ba1a245154017802e198c00f40178012005c5168193021628ba00fc00300a5005e00485a5002e004c002897100ce007c0a3822f08c5005e0048011022e005a00fca7b032629f200bc013002e3a644ef80bf02c50026009800900090076029943700d9002604e804b0012027453c40098a9a002200dc01d003628f200ed20f0091006e7ff8f8f0c6a0494a9a40158bbe03aa000c0ff0001004e014800080230254000400d82060422004ce9f09ba29d2001c5e3000200a40028001000600ac04f802900120054008801b17f6427c4af801303ba36cc00680710c6a00c404f85a502020154040849114c9006e0008011006200ac04f85a500fa01845b9830d17ee0034080801f0176010c040823f00360072008c0010c6a00ac018809f0b4a01f4030802116e60c345fb800d0176010c2ea80110036283c26e805480430004015809f00522fec84f895f002636cc567401580020024001802b013e00a40108bfb213e257c6d98023159e004e0008029002a004c84f835d0482366a011c031000e008c01f8a3c8047483c040810d007500860008635005600c404f85a500fa01845b9830d17ee003405d80430022006c0808055003a084c0698080803f00c45a181008037077438c835d004e19ecaa440098012001c01f8a2a8023000418680af00524c4481b4009800200ac01480032916027c03e80610012257c5b98bf7001a01142f440098002000c018802b013e00a4030800917f62dcc184800d00ee01b404f83c70b4a01f44b7801101362acc55589bb15690046a4783de80130004001802b00520184004909f16e6048418480872b01002601581dd1b660024006c0010052519a004c007145600ac03884911445000e003802d007200040088003061a00a4003802b005a2dcc009809f12be427c5fd8031001a0022008c00100060c34014802b005a2dcc141809e801b050c01180111b4217d4006820f1c164624706400da41e28f2004c02d000e268c26e8090800700040148031005600d403080bb015e000c16485c70b9200242e094ed206e4b1c054800d034206d4050824b0cfe004c08a400d800202bc00185c7001200a481b808d006253b4003802b006a027c2d2807d00c2199400d80e501b600b45b98bfb213e0a0c4af90bb1b420034028881d028a02ac6d3400d8002001c00185c7001202bc0149037005600b45b989a3013e17240fd895f213e2fec02384dd1c6a2762001c001013e16dc0018009006a00a4073801f080a003200fc001000600240578029206e027c2db802b0042007c01281a10bd2020c125402d820a0002012c0010042009400f80350006002407382eb015e00a481b92c70a3e001c015807d00c2006c06d802d2222010420d802f017a0a8c11f809705fa2dcc39e808f1f224482017c0010052003c5698951264a13ba016c001015e001c030807d0036036c07286650042009401a80030012039c1758029013e16dc0168975168e173415782a30b9e003c02089511f29008600080350006002407382f3015e00a481b92c7006253b4015800700fa0184010801b01ca3f1c01740218042028c01940218b9a19ec0da4009800200d403082f5018a0caa001c0010052001c018802b006a027c2d280610c4a189c19591410006039c0109311001e02342f585bd0b8a00dc0da867f0012016c4a880ed019231847028e011bfe09640084047800200a400b4041800200a40038937007328ac26e80628063000401a802900c20bc41bf80d90656171c12f402b800200a40ab80d1000200ac0b1807d0052055c003813f013e0134023803100722b3c9078049000900e608180cb03b20102018c001008e00ac09f80290cca00e49078101006100e6000802b000e013401485d100722562020c5dd03663cc402040478056001c023804c8093137451b4047800200a4044893680570004014815701ba01f4084934902c608f40ed812b0bbe03cc929835d005608540569581024100e626e8a7a806b000404f8029064243840008061013e0c2c190808b015e011c0688c9f046e08cc01c8035037206940ce85cd0cfa0782023c00106160c44030809f0642022c05788f30052001c0fa8bcb046e08cc10f8039006a06e400781a50b9a177c02d80ed12a237c47018e051bce3824094833705621bca022c11903b9000e000807d00c2) (q (ReplayFast.packedGroup 1 0x1e32085d1235a201a002c0030012001402985a50cc600642ea806d235a001c33180190baa46b42d280cd0a36004c00740079b1228aa002ca25000e) (ReplayFast.packedGroup 0 0x1f000628b40048005140a042c3418a2f000e0d7c00e83550001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33264 : (runProg 6 (evenMask 217) (s33264,get4 s33264 0) p33264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h36 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R Z5046 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1850,(R Z5816 u107 107),Z1850,Z1850⟩,⟨(R u57 Z2936 57),(R Z7069 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4184 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1080,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1080,Z1080⟩,⟨(R u71 Z2016 71),(R Z6174 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7333 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4595 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5353 u36 36) u90 90) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2330,Z6502,Z2330,Z2330⟩,⟨Z3458,(R Z7735 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u44 Z561 44),(R Z4869 u107 107),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1594,Z5630,Z1594,Z1594⟩,⟨Z2586,Z6884,Z2586,Z2586⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u53 53),Z5958,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2956 121),Z7113,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4267 u36 36) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1121,Z1121⟩,⟨Z2074,Z6273,Z2074,Z2074⟩,⟨(R u126 Z3306 126),(R Z7437 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4687 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1388 91),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2402,(R Z6551 u28 28),Z2402,Z2402⟩,Z3521⟩,⟨⟨Z625,(R (R Z4913 u20 20) u84 84),Z625,Z625⟩,⟨(R Z1653 u80 80),(R Z5686 u36 36),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u119 Z2658 119),Z6906,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4095,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,(R (R Z5113 u20 20) u84 84),Z873,Z873⟩,⟨(R Z1945 u46 46),Z6029,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3029 57),(R Z7173 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,(R Z4399 u114 114),Z294,Z294⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),Z6359,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,(R Z7524 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z446,(R (R (R Z4758 u20 20) u84 84) u106 106),Z446,Z446⟩,⟨Z1484,Z5541,Z1484,Z1484⟩,⟨(R Z2448 u107 107),Z6677,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3566⟩,⟨⟨Z653,(R Z4944 u90 90),Z653,Z653⟩,⟨(R u65 Z1701 65),Z5736,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 (R u117 Z2749 117) 119),(R Z6941 u80 80),(R u119 (R u117 Z2749 117) 119),(R u119 (R u117 Z2749 117) 119)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4147 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5132 u20 20) u36 36) u84 84) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1972,(R Z6111 u80 80),Z1972,Z1972⟩,⟨(R Z3123 u108 108),Z7243,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),Z4523,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5286 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2261 44),Z6422,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3420,(R Z7592 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z514 u27 27),(R Z4798 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1555,Z5586,Z1555,Z1555⟩,⟨(R (R Z2503 u80 80) u108 108),Z6767,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3617⟩,⟨⟨(R Z701 u80 80),(R Z5013 u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5774 u106 106) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u126 Z2818 126),Z7003,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z5060 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1857,(R Z5826 u114 114),Z1857,Z1857⟩,⟨(R u57 Z2942 57),(R Z7073 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z188 u84 84),Z4199,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1100 u30 30),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6190,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R Z3234 u64 64),(R Z7356 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4616 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1370 91),(R Z5365 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2339,Z6510,Z2339,Z2339⟩,⟨Z3472,(R Z7752 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z580,Z4876,Z580,Z580⟩,⟨Z1603,(R (R (R Z5663 u36 36) u106 106) u107 107),Z1603,Z1603⟩,⟨(R Z2635 u55 55),Z6888,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4014 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1903 117),Z5974,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2963 121),Z7123,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,(R Z4283 u90 90),Z268,Z268⟩,⟨Z1126,(R (R Z5192 u20 20) u84 84),Z1126,Z1126⟩,⟨(R Z2080 u120 120),(R Z6302 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3322,(R (R Z7448 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),Z4734,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1392 91),(R (R Z5391 u90 90) u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,(R Z6562 u28 28),Z2415,Z2415⟩,Z3528⟩,⟨⟨Z631,(R (R Z4920 u20 20) u84 84),Z631,Z631⟩,⟨(R Z1658 u80 80),(R (R Z5697 u36 36) u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2668,Z6920,Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4119,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1951,Z6058,Z1951,Z1951⟩,⟨(R u121 Z3046 121),(R (R Z7192 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z298,(R Z4431 u106 106),Z298,Z298⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5241 u114 114),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u44 Z2197 44),Z6374,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3378,Z7547,Z3378,Z3378⟩⟩,⟨⟨Z459,(R (R (R Z4762 u20 20) u84 84) u114 114),Z459,Z459⟩,⟨(R Z1495 u125 125),(R (R Z5545 u106 106) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2452 u107 107),Z6713,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3589⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4968,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1718,Z5752,Z1718,Z1718⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6954,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z5140 u20 20) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1976,Z6127,Z1976,Z1976⟩,⟨(R u62 Z3181 62),(R Z7294 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4547,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5297,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6442,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3428,(R Z7646 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u91 Z525 91),Z4830,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1578 u27 27),Z5603,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨Z705,(R Z5020 u106 106),Z705,Z705⟩,⟨(R Z1789 u36 36),(R Z5788 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u119 (R u117 Z2865 117) 119),Z7042,(R u119 (R u117 Z2865 117) 119),(R u119 (R u117 Z2865 117) 119)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z774,(R (R (R Z5064 u20 20) u84 84) u107 107),Z774,Z774⟩,⟨(R Z1866 u108 108),(R Z5842 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2946 57),(R Z7080 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4219 u107 107),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1104,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1104,Z1104⟩,⟨(R u56 Z2044 56),Z6206,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u119 Z3255 119),Z7383,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4627 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2346 u125 125),Z6526,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3498⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4892 u114 114),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5670 u36 36) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2645 119),Z6892,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4055,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,Z5994,Z1919,Z1919⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z285,(R Z4311 u90 90),Z285,Z285⟩,⟨(R u7 Z1132 7),(R Z5200 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6322 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,Z7493,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),Z4749,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1430 91),(R (R Z5407 u90 90) u114 114),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2426,Z6594,Z2426,Z2426⟩,Z3534⟩,⟨⟨Z641,(R Z4927 u106 106),Z641,Z641⟩,⟨(R u1 Z1672 1),(R Z5715 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2700,Z6927,Z2700,Z2700⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5121 u20 20) u84 84) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1955,Z6078,Z1955,Z1955⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z307 7),Z4443,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1182,Z5267,Z1182,Z1182⟩,⟨(R u44 Z2245 44),Z6394,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3385,Z7579,Z3385,Z3385⟩⟩,⟨⟨Z477,(R Z4768 u90 90),Z477,Z477⟩,⟨(R Z1499 u125 125),(R (R Z5553 u107 107) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2461 44),Z6737,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3595⟩,⟨⟨Z683,(R Z4979 u36 36),Z683,Z683⟩,⟨(R Z1736 u36 36),(R (R Z5759 u106 106) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6975,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4163 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5146 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z6145,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3202 126),(R Z7300 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4559 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5312,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2318 u46 46),Z6462,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3445,(R Z7689 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z547,(R Z4842 u36 36),Z547,Z547⟩,⟨Z1582,(R Z5612 u106 106),Z1582,Z1582⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6830,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3641⟩,⟨⟨(R u7 Z714 7),(R Z5024 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1794,(R (R Z5796 u107 107) u114 114),Z1794,Z1794⟩,⟨(R (R u119 Z2876 119) u120 120),(R Z7053 u80 80),(R (R u119 Z2876 119) u120 120),(R (R u119 Z2876 119) u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3978 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,(R (R Z5068 u20 20) u84 84),Z780,Z780⟩,⟨(R Z1870 u108 108),Z5868,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2951 121),Z7090,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1113,Z1113⟩,⟨Z2061,Z6245,Z2061,Z2061⟩,⟨(R u126 Z3293 126),(R Z7418 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4665,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1381 91),(R (R Z5380 u90 90) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2388 126),(R Z6542 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩,⟨⟨Z609,(R (R Z4908 u20 20) u84 84),Z609,Z609⟩,⟨Z1637,(R (R (R Z5674 u36 36) u107 107) u114 114),Z1637,Z1637⟩,⟨(R u119 Z2651 119),Z6896,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6010,Z1928,Z1928⟩,⟨Z3018,Z7153,Z3018,Z3018⟩⟩,⟨⟨Z290,(R Z4383 u106 106),Z290,Z290⟩,⟨(R u7 Z1143 7),Z5224,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6338 u80 80),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3353,Z7513,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4754 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z5532 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2435,Z6642,Z2435,Z2435⟩,Z3548⟩,⟨⟨Z649,Z4935,Z649,Z649⟩,⟨(R u65 Z1694 65),(R Z5723 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6935 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R (R Z5128 u20 20) u36 36) u84 84) u106 106),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1966,Z6094,Z1966,Z1966⟩,⟨(R Z3118 u108 108),(R Z7217 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4469 u36 36),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R Z5276 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2252 44),(R Z6410 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3412,(R Z7588 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4778 u114 114),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u126 Z1541 126),Z5565,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2482,(R Z6749 u80 80),Z2482,Z2482⟩,Z3611⟩,⟨⟨Z695,(R Z5002 u106 106),Z695,Z695⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5766 u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u62 Z2790 62),Z6986,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3827⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4171 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1070,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z6151,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),Z7320,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4568 u106 106) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5338 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2322,Z6482,Z2322,Z2322⟩,⟨Z3452,(R Z7694 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4862 u106 106) u114 114),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u91 Z1586 91),(R (R Z5619 u107 107) u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2581,(R Z6841 u28 28),Z2581,Z2581⟩,Z3647⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),(R (R Z5805 u107 107) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 (R Z2899 u55 55) 56) u64 64),Z7061,(R (R u56 (R Z2899 u55 55) 56) u64 64),(R (R u56 (R Z2899 u55 55) 56) u64 64)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z5056,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1851,(R Z5817 u114 114),Z1851,Z1851⟩,⟨(R u57 Z2938 57),(R Z7070 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z180,(R (R Z4186 u20 20) u84 84),Z180,Z180⟩,⟨Z1082,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6178,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3211,Z7334,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z336 7),(R Z4596 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5354 u36 36) u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2332,Z6503,Z2332,Z2332⟩,⟨Z3469,(R Z7741 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4870 u107 107) u114 114),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1595,(R Z5638 u114 114),Z1595,Z1595⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u53 53),Z5962,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2957 121),(R Z7118 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,(R (R (R Z5181 u20 20) u84 84) u114 114),Z1123,Z1123⟩,⟨(R Z2077 u120 120),Z6286,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3315 u120 120),(R Z7439 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z387,(R Z4691 u114 114),Z387,Z387⟩,⟨(R u91 Z1389 91),(R (R Z5385 u90 90) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,(R Z6557 u28 28),Z2404,Z2404⟩,Z3522⟩,⟨⟨Z626,(R (R Z4914 u20 20) u84 84),Z626,Z626⟩,⟨(R Z1655 u80 80),(R Z5691 u36 36),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2663,Z6911,Z2663,Z2663⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4099 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z881,(R (R Z5114 u20 20) u84 84),Z881,Z881⟩,⟨(R Z1948 u46 46),Z6030,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3030 57),Z7176,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z295,Z4415,Z295,Z295⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5234,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u44 Z2191 44),(R Z6362 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3373,(R Z7528 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z452,(R (R (R Z4759 u20 20) u84 84) u107 107),Z452,Z452⟩,⟨Z1485,(R (R Z5542 u106 106) u107 107),Z1485,Z1485⟩,⟨(R Z2449 u107 107),Z6678,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3568⟩,⟨⟨Z654,(R (R Z4946 u90 90) u114 114),Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5741 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2755 117),Z6947,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R (R Z5136 u20 20) u36 36) u84 84),Z1023,Z1023⟩,⟨Z1973,Z6114,Z1973,Z1973⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4527,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5290,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6426,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z515,(R Z4816 u106 106),Z515,Z515⟩,⟨Z1557,(R Z5587 u36 36),Z1557,Z1557⟩,⟨(R Z2504 u80 80),Z6773,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3618⟩,⟨⟨(R Z702 u80 80),(R Z5014 u106 106),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1765,(R (R Z5777 u106 106) u114 114),Z1765,Z1765⟩,⟨(R u119 (R u117 Z2862 117) 119),Z7016,(R u119 (R u117 Z2862 117) 119),(R u119 (R u117 Z2862 117) 119)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z769,(R (R (R Z5061 u20 20) u36 36) u84 84),Z769,Z769⟩,⟨Z1860,(R Z5827 u114 114),Z1860,Z1860⟩,⟨(R u57 Z2943 57),(R Z7074 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z189,Z4203,Z189,Z189⟩,⟨(R Z1101 u30 30),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6194 u28 28),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z3245 119),(R Z7359 u28 28),(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4619 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),(R Z5366 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2342 u125 125),Z6514,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3475,(R Z7756 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z586,Z4882,Z586,Z586⟩,⟨Z1606,(R (R Z5664 u36 36) u106 106),Z1606,Z1606⟩,⟨(R u119 Z2640 119),Z6889,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),Z5978,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7129 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4291 u90 90) u114 114),Z269,Z269⟩,⟨Z1127,(R Z5194 u90 90),Z1127,Z1127⟩,⟨(R Z2081 u120 120),(R Z6306 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3326,(R (R Z7451 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z4741 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1393 91),(R Z5392 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2422,(R Z6563 u28 28),Z2422,Z2422⟩,Z3530⟩,⟨⟨Z632,(R Z4921 u90 90),Z632,Z632⟩,⟨Z1659,(R Z5707 u36 36),Z1659,Z1659⟩,⟨(R u56 Z2671 56),Z6924,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4122 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1952,(R Z6062 u28 28),Z1952,Z1952⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7193 u80 80),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4435 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5245,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2198 44),Z6378,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3380,Z7564,Z3380,Z3380⟩⟩,⟨⟨Z460,(R (R Z4763 u20 20) u84 84),Z460,Z460⟩,⟨(R Z1496 u125 125),(R Z5549 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2453 u107 107),Z6720,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3591⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4971,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1729,(R (R Z5754 u106 106) u107 107),Z1729,Z1729⟩,⟨(R u117 Z2764 117),(R Z6961 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5141 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1977,(R Z6130 u28 28),Z1977,Z1977⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7295 u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4551,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5301 u114 114),Z1235,Z1235⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨Z3430,(R Z7647 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4839 u36 36) u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1579 u27 27),Z5606,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u57 Z2515 57),Z6807,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3633⟩,⟨⟨(R u7 Z707 7),(R Z5021 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1790 u36 36),(R (R Z5790 u107 107) u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u119 (R u117 Z2866 117) 119),(R Z7043 u28 28),(R u119 (R u117 Z2866 117) 119),(R u119 (R u117 Z2866 117) 119)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,(R (R Z5065 u20 20) u84 84),Z777,Z777⟩,⟨Z1867,Z5846,Z1867,Z1867⟩,⟨(R u57 Z2947 57),Z7084,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z194,Z4223,Z194,Z194⟩,⟨Z1105,(R (R Z5167 u20 20) u84 84),Z1105,Z1105⟩,⟨(R Z2052 u36 36),Z6209,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u119 Z3257 119),Z7385,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u7 Z344 7),Z4643,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1376 91),(R (R Z5374 u90 90) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2377 126),Z6527,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3500⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4893 u114 114),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5671 u36 36) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u119 Z2646 119),Z6893,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4059 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7140,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z287,Z4371,Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5202 u90 90) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z6325 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,Z7504,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),Z4750,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5410 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2429,Z6602,Z2429,Z2429⟩,Z3545⟩,⟨⟨Z644,Z4929,Z644,Z644⟩,⟨(R u1 Z1675 1),(R Z5716 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6932 u80 80),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4134 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5122 u20 20) u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1957,Z6079,Z1957,Z1957⟩,⟨(R (R Z3093 u28 28) u64 64),Z7207,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4447 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,(R (R Z5268 u106 106) u107 107),Z1184,Z1184⟩,⟨(R u44 Z2246 44),Z6402,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3386,Z7580,Z3386,Z3386⟩⟩,⟨⟨(R Z487 u90 90),Z4771,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u126 Z1530 126),(R Z5557 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,(R Z6738 u28 28),Z2463,Z2463⟩,Z3596⟩,⟨⟨Z684,Z4983,Z684,Z684⟩,⟨(R Z1738 u36 36),(R (R Z5760 u106 106) u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6976,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z5147 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1990 7),Z6146,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),(R Z7301 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4563 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5329 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2319 u46 46),Z6466,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,(R Z7690 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z548,(R Z4848 u36 36),Z548,Z548⟩,⟨Z1583,(R Z5615 u106 106),Z1583,Z1583⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6831,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3642⟩,⟨⟨(R u7 Z716 7),(R Z5027 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),(R Z5797 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2891 56),Z7054,(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3979 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z782,(R (R Z5071 u20 20) u84 84),Z782,Z782⟩,⟨Z1871,Z5903,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z7096,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4251,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5173 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2067,Z6247,Z2067,Z2067⟩,⟨(R u126 Z3294 126),(R (R Z7424 u28 28) u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4667,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1384 91),(R (R Z5381 u90 90) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2390 126),(R Z6546 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3506⟩,⟨⟨Z615,(R (R Z4910 u20 20) u84 84),Z615,Z615⟩,⟨Z1641,(R (R Z5678 u36 36) u107 107),Z1641,Z1641⟩,⟨(R u119 Z2652 119),Z6898,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4083 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R (R Z5107 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6017,Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z7158,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z291,(R Z4384 u106 106),Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z5225 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2138 44),(R Z6342 u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3355,Z7514,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4755 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),Z5535,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2437,Z6646,Z2437,Z2437⟩,Z3550⟩,⟨⟨Z650,Z4936,Z650,Z650⟩,⟨(R u65 Z1695 65),(R Z5724 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6938 u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4139 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R (R (R Z5129 u20 20) u36 36) u84 84) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1968,Z6102,Z1968,Z1968⟩,⟨Z3119,(R Z7238 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4473 u36 36) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R (R Z5279 u107 107) u114 114),Z1210,Z1210⟩,⟨(R u44 Z2254 44),(R Z6411 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4783,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1542 126),Z5570,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2488,Z6753,Z2488,Z2488⟩,Z3613⟩,⟨⟨Z696,Z5004,Z696,Z696⟩,⟨(R Z1760 u106 106),(R (R Z5768 u106 106) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 Z2792 62),(R Z6994 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3829⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4172 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1076,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6158,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3207 126),(R Z7322 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4583 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1296,(R (R Z5342 u90 90) u106 106),Z1296,Z1296⟩,⟨Z2323,Z6486,Z2323,Z2323⟩,⟨Z3454,(R Z7695 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u44 Z555 44),(R Z4866 u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u91 Z1590 91),(R Z5624 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,(R Z6843 u28 28),Z2582,Z2582⟩,Z3649⟩,⟨⟨(R u7 Z723 7),(R Z5036 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1845,(R (R Z5806 u107 107) u114 114),Z1845,Z1845⟩,⟨(R (R u56 (R Z2900 u55 55) 56) u64 64),Z7062,(R (R u56 (R Z2900 u55 55) 56) u64 64),(R (R u56 (R Z2900 u55 55) 56) u64 64)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1854,Z5818,Z1854,Z1854⟩,⟨(R u57 Z2939 57),(R Z7071 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z182,(R (R Z4187 u20 20) u84 84),Z182,Z182⟩,⟨Z1088,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6182,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7338,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4599 u107 107) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1368 91),(R (R Z5363 u90 90) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2334,Z6506,Z2334,Z2334⟩,⟨Z3470,(R Z7748 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z574,(R Z4874 u107 107),Z574,Z574⟩,⟨(R u91 Z1597 91),(R Z5641 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,(R Z6886 u80 80),Z2623,Z2623⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4010 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1900 117),Z5966,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2961 121),Z7120,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R (R Z4275 u90 90) u106 106),Z247,Z247⟩,⟨Z1124,(R (R (R Z5182 u20 20) u84 84) u114 114),Z1124,Z1124⟩,⟨Z2078,(R Z6294 u80 80),Z2078,Z2078⟩,⟨Z3318,(R (R Z7446 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),Z4731,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1390 91),(R (R Z5388 u90 90) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R Z6558 u28 28),Z2407,Z2407⟩,Z3524⟩,⟨⟨Z628,(R (R (R Z4915 u20 20) u84 84) u114 114),Z628,Z628⟩,⟨(R Z1656 u80 80),(R Z5692 u36 36),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2666,Z6918,Z2666,Z2666⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R (R (R Z5115 u20 20) u36 36) u84 84),Z882,Z882⟩,⟨(R Z1949 u46 46),Z6031,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3032 57),Z7179,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z296,Z4419,Z296,Z296⟩,⟨(R u71 Z1167 71),Z5239,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2194 44),Z6366,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3375,(R Z7529 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z453,(R (R Z4760 u20 20) u84 84),Z453,Z453⟩,⟨Z1487,(R Z5543 u106 106),Z1487,Z1487⟩,⟨(R Z2450 u107 107),Z6682,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3569⟩,⟨⟨Z657,(R Z4950 u90 90),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5742 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6951,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,Z3763⟩⟩,⟨⟨⟨Z87,(R (R (R Z4151 u20 20) u84 84) u106 106),Z87,Z87⟩,⟨Z1044,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1044,Z1044⟩,⟨Z1974,Z6118,Z1974,Z1974⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7290,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4531 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1232 u120 120),(R Z5292 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6430,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3425,(R Z7595 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z518 u27 27),(R Z4817 u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1563,(R Z5590 u36 36),Z1563,Z1563⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6783 u28 28) u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3619⟩,⟨⟨Z703,(R (R Z5015 u106 106) u114 114),Z703,Z703⟩,⟨(R Z1787 u36 36),(R (R Z5778 u106 106) u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u119 (R u117 Z2863 117) 119),Z7024,(R u119 (R u117 Z2863 117) 119),(R u119 (R u117 Z2863 117) 119)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z770,(R (R Z5062 u20 20) u84 84),Z770,Z770⟩,⟨Z1863,Z5831,Z1863,Z1863⟩,⟨(R u57 Z2944 57),(R Z7075 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4211,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,Z6198,Z2030,Z2030⟩,⟨(R u119 Z3246 119),Z7364,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4623,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1373 91),(R (R Z5367 u90 90) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2344 u125 125),Z6515,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,(R Z7757 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z593 u80 80),Z4887,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1614,(R (R Z5665 u36 36) u106 106),Z1614,Z1614⟩,⟨Z2642,Z6890,Z2642,Z2642⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4050 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1911 117),Z5986,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2965,(R Z7132 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z270,(R Z4307 u90 90),Z270,Z270⟩,⟨Z1128,(R Z5197 u90 90),Z1128,Z1128⟩,⟨(R Z2082 u120 120),(R (R Z6310 u28 28) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3328,Z7490,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),Z4744,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1426 91),(R Z5395 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2423,Z6570,Z2423,Z2423⟩,Z3531⟩,⟨⟨Z635,Z4924,Z635,Z635⟩,⟨(R u1 Z1663 1),(R (R Z5708 u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2677 56),Z6925,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4123 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5119 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,Z6070,Z1953,Z1953⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7197 u80 80),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4439,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5258 u106 106),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2207,Z6382,Z2207,Z2207⟩,⟨Z3382,(R Z7568 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z462,(R (R Z4766 u20 20) u84 84),Z462,Z462⟩,⟨(R Z1497 u125 125),(R Z5550 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2454,Z6731,Z2454,Z2454⟩,Z3593⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4973 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1734 u36 36),(R (R (R Z5755 u106 106) u107 107) u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6972 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1981 7),Z6138,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3200 126),(R Z7298 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4555 u106 106) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R Z5302 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z6454 u28 28),Z2310,Z2310⟩,⟨Z3441,(R Z7649 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4840 u36 36) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1580 91),Z5607,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6808 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩,⟨⟨(R u7 Z710 7),(R Z5022 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5791 u107 107),Z1791,Z1791⟩,⟨(R u119 Z2868 119),Z7048,(R u119 Z2868 119),(R u119 Z2868 119)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3903 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,(R (R Z5066 u20 20) u84 84),Z778,Z778⟩,⟨(R Z1868 u108 108),Z5852,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2948 57),(R Z7085 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4227,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5170 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2057,Z6222,Z2057,Z2057⟩,⟨(R Z3260 u125 125),(R Z7400 u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4647,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1377 91),(R (R Z5375 u90 90) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2382 126),(R Z6538 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4904 u20 20) u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5672 u36 36) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2647,Z6894,Z2647,Z2647⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5104 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6002,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7146,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z288,(R Z4375 u36 36),Z288,Z288⟩,⟨(R u7 Z1137 7),(R Z5203 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z6326 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z7507,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4751 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5522 u36 36) u106 106),Z1447,Z1447⟩,⟨Z2430,Z6610,Z2430,Z2430⟩,Z3546⟩,⟨⟨Z646,Z4930,Z646,Z646⟩,⟨(R u65 Z1689 65),(R Z5718 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6933 u80 80),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4135 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5125 u20 20) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1963,Z6081,Z1963,Z1963⟩,⟨Z3106,Z7210,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z309 7),Z4463,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u56 Z1191 56),(R (R Z5271 u106 106) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2248 44),Z6406,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3388,Z7581,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u106 106),(R Z4774 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u126 Z1535 126),(R Z5560 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2472 44),Z6743,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3609⟩,⟨⟨Z686,Z4989,Z686,Z686⟩,⟨Z1739,(R (R Z5762 u106 106) u114 114),Z1739,Z1739⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6979,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1992 7),Z6149,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),(R Z7302 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4564 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5330 u90 90) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2320 u46 46),Z6470,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3449,(R Z7691 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4859 u106 106) u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u91 Z1584 91),(R Z5616 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2570,Z6832,Z2570,Z2570⟩,Z3644⟩,⟨⟨(R u7 Z719 7),(R Z5030 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R Z5800 u107 107),Z1814,Z1814⟩,⟨(R u56 Z2894 56),Z7055,(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,(R (R Z5072 u20 20) u84 84),Z783,Z783⟩,⟨Z1873,(R Z5915 u28 28),Z1873,Z1873⟩,⟨(R u121 Z2953 121),(R Z7097 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z5176 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2069,Z6269,Z2069,Z2069⟩,⟨(R u126 Z3302 126),(R Z7431 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4668,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1386 91),(R (R Z5382 u90 90) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u126 Z2394 126),(R Z6547 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3517⟩,⟨⟨Z620,(R (R (R Z4911 u20 20) u84 84) u106 106),Z620,Z620⟩,⟨Z1643,(R (R Z5679 u36 36) u107 107),Z1643,Z1643⟩,⟨(R u119 Z2656 119),Z6899,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3713⟩⟩,⟨⟨⟨Z35,(R Z4087 u107 107),Z35,Z35⟩,⟨Z859,(R (R Z5108 u20 20) u84 84),Z859,Z859⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z7164,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,(R Z4387 u107 107),Z292,Z292⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2140 44),Z6350,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3357,Z7515,Z3357,Z3357⟩⟩,⟨⟨Z436,(R (R (R Z4756 u20 20) u36 36) u84 84),Z436,Z436⟩,⟨(R Z1471 u30 30),(R Z5536 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2441,Z6654,Z2441,Z2441⟩,Z3563⟩,⟨⟨Z651,(R Z4941 u90 90),Z651,Z651⟩,⟨(R u65 Z1698 65),(R Z5726 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u119 (R u117 Z2746 117) 119),(R Z6939 u80 80),(R u119 (R u117 Z2746 117) 119),(R u119 (R u117 Z2746 117) 119)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4142 u20 20) u36 36) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R (R Z5130 u20 20) u36 36) u84 84),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1969,Z6106,Z1969,Z1969⟩,⟨(R Z3120 u108 108),Z7240,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4515 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R Z5283 u107 107),Z1222,Z1222⟩,⟨(R u44 Z2255 44),Z6414,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3415,(R Z7590 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4793 u90 90) u114 114),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R Z5575 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2501 u108 108),(R Z6754 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3615⟩,⟨⟨(R Z699 u80 80),Z5010,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5772 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6995 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4182 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1077,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6162,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3208 126),Z7326,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4584 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5344 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2325,(R Z6494 u28 28),Z2325,Z2325⟩,⟨Z3455,Z7730,Z3455,Z3455⟩⟩,⟨⟨Z557,(R Z4867 u106 106),Z557,Z557⟩,⟨(R u91 Z1591 91),(R Z5626 u114 114),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2584,(R Z6845 u28 28),Z2584,Z2584⟩,Z3651⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1847,(R Z5809 u107 107),Z1847,Z1847⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z7063,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z5059 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1856,(R Z5823 u114 114),Z1856,Z1856⟩,⟨(R u57 Z2941 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z185,(R Z4191 u90 90),Z185,Z185⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),Z6186,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7347,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4600 u107 107) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1369 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2336,Z6507,Z2336,Z2336⟩,⟨Z3471,(R Z7751 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z575,(R Z4875 u107 107),Z575,Z575⟩,⟨(R u91 Z1598 91),(R Z5642 u114 114),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2629,Z6887,Z2629,Z2629⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4011 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,(R Z5970 u80 80),Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z7121,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,(R (R Z4279 u90 90) u107 107),Z267,Z267⟩,⟨Z1125,(R (R Z5185 u20 20) u84 84),Z1125,Z1125⟩,⟨(R Z2079 u120 120),(R Z6298 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,(R (R Z7447 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4733 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),(R (R Z5389 u90 90) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2413,(R Z6559 u28 28),Z2413,Z2413⟩,Z3527⟩,⟨⟨Z629,(R (R Z4919 u20 20) u84 84),Z629,Z629⟩,⟨(R Z1657 u80 80),(R (R Z5696 u36 36) u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2667 56),Z6919,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R (R Z5116 u20 20) u84 84),Z884,Z884⟩,⟨(R Z1950 u46 46),Z6046,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z3045 121),Z7182,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z297,Z4427,Z297,Z297⟩,⟨(R u71 Z1169 71),Z5240,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2196 44),Z6370,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3376,Z7539,Z3376,Z3376⟩⟩,⟨⟨Z456,(R (R Z4761 u20 20) u84 84),Z456,Z456⟩,⟨Z1490,(R Z5544 u106 106),Z1490,Z1490⟩,⟨Z2451,Z6702,Z2451,Z2451⟩,Z3570⟩,⟨⟨Z663,(R Z4951 u90 90),Z663,Z663⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6953,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4152 u20 20) u84 84) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7293 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4532 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5296,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6438,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3427,(R Z7645 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z519 u27 27),Z4827,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1574 u27 27),(R Z5602 u114 114),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6791 u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3620⟩,⟨⟨(R Z704 u80 80),(R Z5019 u106 106),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1788 u36 36),(R Z5781 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u119 (R u117 Z2864 117) 119),(R Z7038 u80 80),(R u119 (R u117 Z2864 117) 119),(R u119 (R u117 Z2864 117) 119)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z771,(R (R (R Z5063 u20 20) u84 84) u106 106),Z771,Z771⟩,⟨(R Z1865 u108 108),(R Z5841 u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2945 57),(R Z7077 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4215 u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1103,(R (R Z5165 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u56 Z2038 56),Z6202,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u119 Z3254 119),Z7365,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1374 91),(R Z5371 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2345 u125 125),Z6522,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3491,(R Z7766 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4888,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5666 u36 36) u106 106) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2644 119),(R Z6891 u28 28),(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4051 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),(R Z5990 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z271,(R Z4308 u90 90),Z271,Z271⟩,⟨Z1129,(R (R Z5198 u90 90) u106 106),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R (R Z6311 u28 28) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3333,(R Z7491 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R Z4745 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),(R Z5401 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2425,Z6574,Z2425,Z2425⟩,Z3533⟩,⟨⟨Z638,Z4926,Z638,Z638⟩,⟨(R u1 Z1666 1),(R (R Z5711 u106 106) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6926,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5120 u20 20) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1954,Z6074,Z1954,Z1954⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7200 u80 80),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4440,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5262 u114 114),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u44 Z2243 44),Z6390,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z464,(R (R Z4767 u20 20) u84 84),Z464,Z464⟩,⟨(R Z1498 u125 125),(R Z5552 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2459 44),(R Z6733 u80 80),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3594⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4977,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1735 u36 36),(R (R Z5756 u106 106) u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2772,Z6973,Z2772,Z2772⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z5143 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6142,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3201 126),(R Z7299 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4556 u106 106) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),Z5305,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2316 u46 46),Z6458,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,Z7673,Z3443,Z3443⟩⟩,⟨⟨Z546,(R Z4841 u36 36),Z546,Z546⟩,⟨Z1581,(R (R Z5611 u106 106) u114 114),Z1581,Z1581⟩,⟨(R u121 Z2547 121),(R Z6829 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3637⟩,⟨⟨(R u7 Z713 7),(R (R Z5023 u107 107) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1792,(R Z5794 u107 107),Z1792,Z1792⟩,⟨(R u119 Z2869 119),Z7051,(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3975,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z779,(R (R (R Z5067 u20 20) u84 84) u114 114),Z779,Z779⟩,⟨(R Z1869 u108 108),(R Z5862 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2949 121),Z7087,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4231 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z5171 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2058,Z6226,Z2058,Z2058⟩,⟨(R u126 Z3291 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4651 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1379 91),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2384 126),(R Z6539 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩,⟨⟨Z599,(R (R (R Z4905 u20 20) u84 84) u90 90),Z599,Z599⟩,⟨Z1634,(R (R Z5673 u36 36) u107 107),Z1634,Z1634⟩,⟨Z2649,Z6895,Z2649,Z2649⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1927,Z6006,Z1927,Z1927⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7147,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,Z4379,Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5206 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z6330 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R Z7512 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5523 u36 36) u107 107),Z1461,Z1461⟩,⟨Z2431,Z6622,Z2431,Z2431⟩,Z3547⟩,⟨⟨Z647,(R Z4931 u114 114),Z647,Z647⟩,⟨(R u65 Z1692 65),(R (R Z5719 u107 107) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6934 u80 80),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4136 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R (R Z5126 u20 20) u84 84),Z917,Z917⟩,⟨Z1965,Z6082,Z1965,Z1965⟩,⟨Z3115,Z7216,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z312 7),Z4467,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u56 Z1197 56),(R Z5275 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2249 44),(R Z6409 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3390,Z7583,Z3390,Z3390⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4777,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u126 Z1536 126),Z5564,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6746,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3610⟩,⟨⟨Z687,(R (R Z4992 u36 36) u106 106),Z687,Z687⟩,⟨Z1751,(R Z5763 u106 106),Z1751,Z1751⟩,⟨(R u62 Z2789 62),(R Z6982 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3826⟩⟩,⟨⟨⟨Z141,(R (R Z4170 u20 20) u84 84),Z141,Z141⟩,⟨(R u117 Z1067 117),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),Z6150,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),Z7314,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4567 u106 106) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5332 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,Z6471,Z2321,Z2321⟩,⟨Z3451,(R Z7692 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z551,(R Z4861 u106 106),Z551,Z551⟩,⟨(R u91 Z1585 91),(R Z5617 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2576,Z6834,Z2576,Z2576⟩,Z3645⟩,⟨⟨(R u7 Z720 7),Z5031,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1816 u107 107),(R Z5801 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2897 56),Z7060,(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3983,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R (R (R Z5074 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨Z1893,Z5954,Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z7102,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5177 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2071,Z6271,Z2071,Z2071⟩,⟨(R u126 Z3303 126),(R Z7436 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4671,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1387 91),(R (R Z5383 u90 90) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,(R Z6549 u28 28),Z2401,Z2401⟩,Z3519⟩,⟨⟨Z621,(R (R (R Z4912 u20 20) u84 84) u107 107),Z621,Z621⟩,⟨Z1650,(R Z5680 u36 36),Z1650,Z1650⟩,⟨(R u119 Z2657 119),Z6905,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R (R (R Z5109 u20 20) u84 84) u114 114),Z864,Z864⟩,⟨Z1940,Z6022,Z1940,Z1940⟩,⟨(R u57 Z3021 57),Z7170,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z293,Z4391,Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z5229 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2151 44),Z6358,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3359,Z7517,Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R Z4757 u20 20) u84 84),Z440,Z440⟩,⟨(R Z1472 u30 30),Z5540,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2443,Z6666,Z2443,Z2443⟩,Z3564⟩,⟨⟨Z652,(R (R Z4942 u90 90) u106 106),Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5732 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 (R u117 Z2748 117) 119),(R Z6940 u80 80),(R u119 (R u117 Z2748 117) 119),(R u119 (R u117 Z2748 117) 119)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4144 u20 20) u36 36) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5131 u20 20) u36 36) u84 84),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1971,(R Z6110 u80 80),Z1971,Z1971⟩,⟨(R Z3121 u108 108),Z7241,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4519 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),Z5285,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2258 44),Z6418,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3417,(R Z7591 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z493,(R Z4797 u90 90),Z493,Z493⟩,⟨Z1553,(R Z5576 u114 114),Z1553,Z1553⟩,⟨(R (R Z2502 u80 80) u108 108),Z6762,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3616⟩,⟨⟨(R Z700 u80 80),(R (R Z5012 u106 106) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5773 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6999 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4183 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1079,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1079,Z1079⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6163,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u126 Z3209 126),Z7332,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z334,(R Z4587 u106 106),Z334,Z334⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2328,Z6498,Z2328,Z2328⟩,⟨Z3456,(R Z7734 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u44 Z559 44),(R Z4868 u107 107),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u91 Z1592 91),Z5627,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6881,Z2585,Z2585⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R Z5045 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1848,(R Z5810 u107 107),Z1848,Z1848⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7068 u80 80),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33264 ok33264)
